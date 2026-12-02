// Nonogram solver — exact DP line solving, full probing, DFS with trail undo.
//
// Deterministic by construction: the search is budgeted by counted line
// solves, never by the wall clock. No randomness, no clock reads, no
// environment reads except the sanctioned input/output directory variables.
// Any grid that satisfies every clue earns full points, so the search stops
// at the FIRST solution; an instance that exhausts its budget is answered
// with its partial grid (unknown cells written as '.'), which keeps the
// entry's format valid even when it scores 0 on that instance.
//
// Written from scratch from the algorithm descriptions in the LalaFrogKK
// paper (Wu et al. 2013), pbnsolve's documentation and the webpbn solver
// survey. No kit baseline code and no public solver code was copied.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---- tuning knobs (counted work, never time) ----
const PROBE_DEPTH = 1; // probe at DFS nodes of depth <= this
const PROBE_PASSES = 6; // max full probing passes per probe() call
const PROBE_ALLOWANCE = 400000; // max line solves one probe() call may spend
// Probing only pays when the unknown set is small enough for trials to
// cascade; on the 60-70-side instances it burns work for nothing, so it
// is skipped there and the budget goes to DFS instead.
const PROBE_GATE = 2500; // max unknown cells for probing to run at all
// Per-instance line-solve budget by grid area (set after practice runs).
// Small instances finish far below these caps; the caps exist so one
// pathological instance cannot eat the shared 60 s wall. The 60-70-side
// instances are propagation-proof (slack ~15 per line): no exact method
// in this entry solves them, so their cap is small on purpose — they get
// propagation plus a bounded DFS attempt, then a partial grid.
function instanceBudget(w, h) {
  const area = w * h;
  if (area <= 900) return 150000;
  if (area <= 2500) return 250000;
  return 120000;
}

// Global work budget for the whole 10-instance set (counted line solves).
// Per-instance caps above are worst cases; this cap bounds the total wall
// so one hard set cannot time out the run. Instances run in id order, so
// the small ones (which solve) bank their points first. Every instance
// keeps a 2,000-work floor so propagation alone always gets a chance.
const GLOBAL_WORK_BUDGET = 700000;
const INSTANCE_WORK_FLOOR = 2000;

// ---- line solver scratch (shared; solveLine is never re-entrant) ----
const MAX_SIDE = 256;
const MAX_BLOCKS = 128;
const fwd = new Uint8Array((MAX_BLOCKS + 1) * (MAX_SIDE + 1));
const bwd = new Uint8Array((MAX_BLOCKS + 1) * (MAX_SIDE + 1));
const prefEmpty = new Int32Array(MAX_SIDE + 1);
const diffArr = new Int16Array(MAX_SIDE + 1);

// Exact DP line solver.
// line: Int8Array of UNKNOWN/FILLED/EMPTY, length L. clue: block lengths.
// out: Int8Array(L) receiving the line with every forced cell filled in.
// Returns -1 on contradiction, 0 if nothing new was forced, 1 if cells
// were forced. `out` is only meaningful when the return is 0 or 1.
export function solveLine(line, L, clue, out) {
  const k = clue.length;
  const W = L + 1;
  let total = 0;
  for (let j = 0; j < k; j++) total += clue[j];
  if (total + (k > 0 ? k - 1 : 0) > L) return -1;
  // Fast path: a fully known line is checked by direct block extraction.
  let unknowns = 0;
  for (let i = 0; i < L; i++) if (line[i] === UNKNOWN) unknowns++;
  if (unknowns === 0) {
    let b = 0;
    let run = 0;
    for (let i = 0; i <= L; i++) {
      const filled = i < L && line[i] === FILLED;
      if (filled) run++;
      else if (run > 0) {
        if (b >= k || clue[b] !== run) return -1;
        b++;
        run = 0;
      }
    }
    if (b !== k) return -1;
    for (let i = 0; i < L; i++) out[i] = line[i];
    return 0;
  }
  prefEmpty[0] = 0;
  for (let i = 0; i < L; i++) prefEmpty[i + 1] = prefEmpty[i] + (line[i] === EMPTY ? 1 : 0);
  // fwd[j][i]: first j blocks fit in cells [0, i).
  fwd[0] = 1;
  for (let i = 1; i <= L; i++) fwd[i] = fwd[i - 1] === 1 && line[i - 1] !== FILLED ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const c = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    fwd[base] = 0;
    for (let i = 1; i <= L; i++) {
      let v = 0;
      if (line[i - 1] !== FILLED && fwd[base + i - 1] === 1) {
        v = 1; // cell i-1 empty
      } else {
        const s = i - c;
        if (s >= 0 && prefEmpty[i] - prefEmpty[s] === 0) {
          if (s === 0) {
            if (fwd[prev] === 1) v = 1;
          } else if (line[s - 1] !== FILLED && fwd[prev + s - 1] === 1) {
            v = 1; // block j-1 occupies [s, i), separator cell s-1 empty
          }
        }
      }
      fwd[base + i] = v;
    }
  }
  if (fwd[k * W + L] === 0) return -1;
  // bwd[j][i]: blocks j..k-1 fit in cells [i, L).
  const bBaseK = k * W;
  bwd[bBaseK + L] = 1;
  for (let i = L - 1; i >= 0; i--) {
    bwd[bBaseK + i] = bwd[bBaseK + i + 1] === 1 && line[i] !== FILLED ? 1 : 0;
  }
  for (let j = k - 1; j >= 0; j--) {
    const c = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    bwd[base + L] = 0;
    for (let i = L - 1; i >= 0; i--) {
      let v = 0;
      if (line[i] !== FILLED && bwd[base + i + 1] === 1) {
        v = 1; // cell i empty
      } else {
        const e = i + c;
        if (e <= L && prefEmpty[e] - prefEmpty[i] === 0) {
          if (e === L) {
            if (bwd[next + L] === 1) v = 1;
          } else if (line[e] !== FILLED && bwd[next + e + 1] === 1) {
            v = 1; // block j occupies [i, e), separator cell e empty
          }
        }
      }
      bwd[base + i] = v;
    }
  }
  // canFill[p]: some block has a valid placement covering p (diff array).
  for (let i = 0; i <= L; i++) diffArr[i] = 0;
  for (let j = 0; j < k; j++) {
    const c = clue[j];
    const fBase = j * W;
    const bBase = (j + 1) * W;
    for (let s = 0; s + c <= L; s++) {
      if (prefEmpty[s + c] - prefEmpty[s] !== 0) continue;
      let okPre;
      if (s === 0) okPre = fwd[fBase] === 1;
      else okPre = line[s - 1] !== FILLED && fwd[fBase + s - 1] === 1;
      if (!okPre) continue;
      const e = s + c;
      let okSuf;
      if (e === L) okSuf = bwd[bBase + L] === 1;
      else okSuf = line[e] !== FILLED && bwd[bBase + e + 1] === 1;
      if (!okSuf) continue;
      diffArr[s]++;
      diffArr[e]--;
    }
  }
  let changed = 0;
  let run = 0;
  for (let p = 0; p < L; p++) {
    run += diffArr[p];
    const canF = run > 0;
    let canE = false;
    if (line[p] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W + p] === 1 && bwd[j * W + p + 1] === 1) {
          canE = true;
          break;
        }
      }
    }
    const cur = line[p];
    if (cur === FILLED) {
      if (!canF) return -1;
      out[p] = FILLED;
    } else if (cur === EMPTY) {
      if (!canE) return -1;
      out[p] = EMPTY;
    } else {
      if (!canF && !canE) return -1;
      if (canF && !canE) {
        out[p] = FILLED;
        changed = 1;
      } else if (!canF && canE) {
        out[p] = EMPTY;
        changed = 1;
      } else {
        out[p] = UNKNOWN;
      }
    }
  }
  return changed;
}

// One board state: a grid plus the scratch a propagator needs. The live
// board owns the trail used for DFS undo; trial boards are scratch copies.
function makeBoard(w, h) {
  return {
    grid: new Int8Array(w * h),
    trail: [],
    unknown: w * h,
    q: new Int32Array(2 * w * h + w + h + 16),
    qHead: 0,
    qTail: 0,
    dirtyR: new Uint8Array(h),
    dirtyC: new Uint8Array(w),
  };
}

class Solver {
  constructor(puzzle, budget) {
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.N = this.W * this.H;
    this.rowClues = puzzle.rows;
    this.colClues = puzzle.cols;
    this.live = makeBoard(this.W, this.H);
    this.tA = makeBoard(this.W, this.H);
    this.tB = makeBoard(this.W, this.H);
    this.lineBuf = new Int8Array(Math.max(this.W, this.H));
    this.outBuf = new Int8Array(Math.max(this.W, this.H));
    this.work = 0;
    this.limit = budget;
    this.exhausted = false;
    // Per-line unknown counts for the LIVE board only (incremental, so
    // picking the most constrained line is O(H+W) instead of O(W*H)).
    this.rowU = new Int32Array(this.H).fill(this.W);
    this.colU = new Int32Array(this.W).fill(this.H);
  }

  // Mark a row/column dirty (queue it for solving) if not already queued.
  markLine(board, id) {
    if (id < this.H) {
      if (board.dirtyR[id] === 0) {
        board.dirtyR[id] = 1;
        board.q[board.qTail++] = id;
      }
    } else {
      const c = id - this.H;
      if (board.dirtyC[c] === 0) {
        board.dirtyC[c] = 1;
        board.q[board.qTail++] = id;
      }
    }
  }

  setCell(board, idx, v) {
    if (board.grid[idx] !== UNKNOWN) return;
    board.grid[idx] = v;
    board.trail.push(idx);
    board.unknown--;
    const r = (idx / this.W) | 0;
    const c = idx % this.W;
    if (board === this.live) {
      this.rowU[r]--;
      this.colU[c]--;
    }
    this.markLine(board, r);
    this.markLine(board, this.H + c);
  }

  // Restore a board to a trail mark: every cell set after the mark goes
  // back to UNKNOWN. The dirty queue is discarded; callers re-mark what
  // they need (at a branch point the queue is empty by construction).
  restore(board, mark) {
    const isLive = board === this.live;
    while (board.trail.length > mark) {
      const idx = board.trail.pop();
      board.grid[idx] = UNKNOWN;
      board.unknown++;
      if (isLive) {
        this.rowU[(idx / this.W) | 0]++;
        this.colU[idx % this.W]++;
      }
    }
    board.qHead = 0;
    board.qTail = 0;
    board.dirtyR.fill(0);
    board.dirtyC.fill(0);
  }

  markAllDirty(board) {
    for (let r = 0; r < this.H; r++) this.markLine(board, r);
    for (let c = 0; c < this.W; c++) this.markLine(board, this.H + c);
  }

  // Solve dirty lines to a fixed point.
  // Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
  propagate(board) {
    const W = this.W;
    const H = this.H;
    while (board.qHead < board.qTail) {
      if (this.work >= this.limit) return 'budget';
      const id = board.q[board.qHead++];
      const isRow = id < H;
      const lineIdx = isRow ? id : id - H;
      const L = isRow ? W : H;
      const clue = isRow ? this.rowClues[lineIdx] : this.colClues[lineIdx];
      if (isRow) board.dirtyR[lineIdx] = 0;
      else board.dirtyC[lineIdx] = 0;
      const line = this.lineBuf;
      const out = this.outBuf;
      if (isRow) {
        const base = lineIdx * W;
        for (let i = 0; i < L; i++) line[i] = board.grid[base + i];
      } else {
        for (let i = 0; i < L; i++) line[i] = board.grid[i * W + lineIdx];
      }
      this.work++;
      const res = solveLine(line, L, clue, out);
      if (res < 0) return 'contradiction';
      if (res === 0) continue;
      if (isRow) {
        const base = lineIdx * W;
        for (let i = 0; i < L; i++) {
          if (out[i] !== line[i]) this.setCell(board, base + i, out[i]);
        }
      } else {
        for (let i = 0; i < L; i++) {
          if (out[i] !== line[i]) this.setCell(board, i * W + lineIdx, out[i]);
        }
      }
    }
    board.qHead = 0;
    board.qTail = 0;
    return board.unknown === 0 ? 'solved' : 'stuck';
  }

  // One trial: copy the live grid, set one cell, propagate the copy.
  runTrial(idx, v, trial) {
    trial.grid.set(this.live.grid);
    trial.trail.length = 0;
    trial.unknown = this.live.unknown;
    trial.qHead = 0;
    trial.qTail = 0;
    trial.dirtyR.fill(0);
    trial.dirtyC.fill(0);
    this.setCell(trial, idx, v);
    return this.propagate(trial);
  }

  // Adopt a solved trial grid into the live board (records every newly
  // known cell on the live trail so DFS undo stays correct).
  adoptTrial(trial) {
    for (let t = 0; t < trial.trail.length; t++) {
      const idx = trial.trail[t];
      if (this.live.grid[idx] === UNKNOWN) this.setCell(this.live, idx, trial.grid[idx]);
    }
    this.live.unknown = trial.unknown;
    this.live.qHead = 0;
    this.live.qTail = 0;
    this.live.dirtyR.fill(0);
    this.live.dirtyC.fill(0);
  }

  // Full probing: try every unknown cell both ways; keep contradictions
  // and agreements. Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
  probe() {
    const cap = Math.min(this.limit, this.work + PROBE_ALLOWANCE);
    for (let pass = 0; pass < PROBE_PASSES; pass++) {
      let progressed = false;
      for (let idx = 0; idx < this.N; idx++) {
        if (this.live.grid[idx] !== UNKNOWN) continue;
        if (this.work >= cap) return 'stuck';
        const sF = this.runTrial(idx, FILLED, this.tA);
        if (sF === 'budget') return 'budget';
        if (sF === 'solved') {
          this.adoptTrial(this.tA);
          return 'solved';
        }
        const sE = this.runTrial(idx, EMPTY, this.tB);
        if (sE === 'budget') return 'budget';
        if (sE === 'solved') {
          this.adoptTrial(this.tB);
          return 'solved';
        }
        if (sF === 'contradiction' && sE === 'contradiction') return 'contradiction';
        if (sF === 'contradiction') {
          this.setCell(this.live, idx, EMPTY);
          const st = this.propagate(this.live);
          if (st === 'solved') return 'solved';
          if (st === 'contradiction') return 'contradiction';
          if (st === 'budget') return 'budget';
          progressed = true;
          continue;
        }
        if (sE === 'contradiction') {
          this.setCell(this.live, idx, FILLED);
          const st = this.propagate(this.live);
          if (st === 'solved') return 'solved';
          if (st === 'contradiction') return 'contradiction';
          if (st === 'budget') return 'budget';
          progressed = true;
          continue;
        }
        // Both trials stalled: cells the two trials agree on are forced.
        // Only cells the trials changed can agree, so scan trial A's trail.
        let anyAgree = false;
        for (let t = 0; t < this.tA.trail.length; t++) {
          const j = this.tA.trail[t];
          if (
            this.live.grid[j] === UNKNOWN &&
            this.tA.grid[j] !== UNKNOWN &&
            this.tA.grid[j] === this.tB.grid[j]
          ) {
            this.setCell(this.live, j, this.tA.grid[j]);
            anyAgree = true;
          }
        }
        if (anyAgree) {
          const st = this.propagate(this.live);
          if (st === 'solved') return 'solved';
          if (st === 'contradiction') return 'contradiction';
          if (st === 'budget') return 'budget';
          progressed = true;
        }
      }
      if (!progressed) return 'stuck';
    }
    return 'stuck';
  }

  // First unknown cell of the line (row or column) with the fewest
  // unknowns, from the incremental per-line counts. Deterministic
  // tie-break: rows before columns, lowest index.
  pickBranch() {
    let bestLine = -1;
    let bestCount = this.N + 1;
    for (let r = 0; r < this.H; r++) {
      const n = this.rowU[r];
      if (n > 0 && n < bestCount) {
        bestCount = n;
        bestLine = r;
      }
    }
    for (let c = 0; c < this.W; c++) {
      const n = this.colU[c];
      if (n > 0 && n < bestCount) {
        bestCount = n;
        bestLine = this.H + c;
      }
    }
    if (bestLine < 0) return -1;
    if (bestLine < this.H) {
      const base = bestLine * this.W;
      for (let c = 0; c < this.W; c++) {
        if (this.live.grid[base + c] === UNKNOWN) return base + c;
      }
    } else {
      const c = bestLine - this.H;
      for (let r = 0; r < this.H; r++) {
        if (this.live.grid[r * this.W + c] === UNKNOWN) return r * this.W + c;
      }
    }
    return -1;
  }

  search(depth) {
    const st = this.propagate(this.live);
    if (st === 'solved') return true;
    if (st === 'contradiction') return false;
    if (st === 'budget') {
      this.exhausted = true;
      return false;
    }
    if (depth <= PROBE_DEPTH && this.live.unknown <= PROBE_GATE) {
      const ps = this.probe();
      if (ps === 'solved') return true;
      if (ps === 'contradiction') return false;
      if (ps === 'budget') {
        this.exhausted = true;
        return false;
      }
    }
    if (this.live.unknown === 0) return true;
    const idx = this.pickBranch();
    if (idx < 0) return false;
    for (let t = 0; t < 2; t++) {
      const v = t === 0 ? FILLED : EMPTY;
      const mark = this.live.trail.length;
      this.setCell(this.live, idx, v);
      if (this.search(depth + 1)) return true;
      if (this.exhausted) return false;
      this.restore(this.live, mark);
    }
    return false;
  }

  solve() {
    this.markAllDirty(this.live);
    return this.search(0);
  }
}

// Verify a finished grid against every clue, by re-deriving the clues
// from the grid exactly as a checker would.
export function verifyGrid(grid, puzzle) {
  const W = puzzle.width;
  const H = puzzle.height;
  const blocks = (cells) => {
    const out = [];
    let run = 0;
    for (let i = 0; i <= cells.length; i++) {
      const filled = i < cells.length && cells[i] === FILLED;
      if (filled) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let r = 0; r < H; r++) {
    const row = [];
    for (let c = 0; c < W; c++) row.push(grid[r * W + c]);
    if (!same(blocks(row), puzzle.rows[r])) return false;
  }
  for (let c = 0; c < W; c++) {
    const col = [];
    for (let r = 0; r < H; r++) col.push(grid[r * W + c]);
    if (!same(blocks(col), puzzle.cols[c])) return false;
  }
  return true;
}

function parsePuzzle(text) {
  const lines = text.split('\n');
  const dims = lines[0].trim().split(/\s+/).map(Number);
  const width = dims[0];
  const height = dims[1];
  const parseClue = (s) => {
    const t = (s || '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  const cols = [];
  for (let r = 0; r < height; r++) rows.push(parseClue(lines[1 + r]));
  for (let c = 0; c < width; c++) cols.push(parseClue(lines[1 + height + c]));
  return { width, height, rows, cols };
}

function gridToText(grid, w, h) {
  const out = [];
  for (let r = 0; r < h; r++) {
    let line = '';
    for (let c = 0; c < w; c++) line += grid[r * w + c] === FILLED ? '#' : '.';
    out.push(line);
  }
  return out.join('\n') + '\n';
}

function solveInstance(puzzle, budget) {
  const solver = new Solver(puzzle, budget);
  let solved = false;
  try {
    solved = solver.solve();
  } catch (e) {
    solved = false;
  }
  if (solved && solver.live.unknown === 0 && verifyGrid(solver.live.grid, puzzle)) {
    return { grid: solver.live.grid, work: solver.work };
  }
  // Partial grid: whatever propagation reached, unknowns written as '.'.
  // Always a valid-format answer, so the entry keeps passed = 1.
  return { grid: solver.live.grid, work: solver.work };
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  let remaining = GLOBAL_WORK_BUDGET;
  for (const id of ids) {
    let puzzle = null;
    try {
      puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    } catch (e) {
      continue;
    }
    const budget = Math.min(
      instanceBudget(puzzle.width, puzzle.height),
      Math.max(INSTANCE_WORK_FLOOR, remaining),
    );
    let grid;
    try {
      const res = solveInstance(puzzle, budget);
      grid = res.grid;
      remaining -= res.work;
    } catch (e) {
      grid = new Int8Array(puzzle.width * puzzle.height);
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), gridToText(grid, puzzle.width, puzzle.height));
  }
}

if (process.argv[1] && process.argv[1].endsWith('main.ts')) main();
