# Nonogram Solver

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Ajot00/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Ajot00/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A nonogram solver in a single `main.ts` — an entry for the
[make.fun nonogram-solver-01-run-20261202 bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202).

## The solver

`main.ts` (Node 22, built-ins only, no dependencies) answers all 10
instances of a set in one run:

- Exact DP line solving (forward/backward feasibility tables, O(k·L) per
  line) with a dirty-line queue to a fixed point.
- Full probing: every unknown cell tried both ways; contradictions and
  agreements are kept, and a trial that solves the puzzle is adopted.
- Depth-first search with trail-based undo, branching on the first
  unknown cell of the most constrained line, FILLED first, stopping at
  the first solution (any grid satisfying every clue earns full points).
- Work-count budgeting only — the search is cut off by counted line
  solves, never by the wall clock, so two executions are byte-identical.
  An instance that exhausts its budget is answered with its partial
  grid, so every instance is always answered in format.

Practice set: **1,000,000** (10/10 solved) in ~2 s of the 60 s wall.

## Run it

    node cli/makefun.mjs grade-local --kit . --bot . --driver process

## License

MIT — see LICENSE.
