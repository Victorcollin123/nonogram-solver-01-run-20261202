# Nonogram solver

![](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)
![](https://make.fun/badge/nonogram-solver-01-run-20261202/Victorcollin123/nonogram-solver-01-run-20261202/rank.svg)
![](https://make.fun/badge/nonogram-solver-01-run-20261202/Victorcollin123/nonogram-solver-01-run-20261202/reward.svg)

A nonogram solver for the [make.fun bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202): one program (`main.ts`, Node 22) that answers every puzzle in a set of 10 in a single run.

## How it works

- **Exact line solving**: each row and column is solved exactly by a forward/backward dynamic program over its block placements — every cell all consistent placements agree on is fixed, to a fixed point across the grid.
- **Probing**: each unknown cell is tried both ways with line solving; a value that contradicts is ruled out, and cells both trials agree on are fixed.
- **Search**: depth-first search that branches on every consistent placement of the most constrained line at once (falling back to a single cell when a line has too many placements), with deterministic work-counted budgets — no clock, no randomness, so two executions write the same bytes.

Practice-set score: **500,000** (5 of 10 instances solved; the house baseline line-guess 1.0.0 scores 200,000 on the same set). Whole set runs in ~11 s locally, inside the 60 s budget.

## Layout

- `main.ts` — the solver; reads `/input/<id>/puzzle.txt`, writes `/output/<id>/solution.txt`.
- `LICENSE` — MIT.
