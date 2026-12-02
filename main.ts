// Nonogram solver: exact line solving (DP over block placements) to a fixed
// point, root probing, then deterministic depth-first search over the most
// constrained line's first unknown cell. No clock, no randomness: every budget
// is counted in line solves, so two executions write the same bytes.
//
// puzzle.txt: "<width> <height>", then one line of block lengths a row, top to
// bottom, then one a column, left to right; an empty line's clue is "0".
// solution.txt: one line a row, '#' filled and '.' empty.
//
// Written fresh for nonogram-solver-01-run-20261202 (2 Dec 2026).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Work budgets, counted in line solves (deterministic, never the clock).
// Sized so the whole 10-puzzle set finishes in ~10 s locally: the server's
// sandbox is slower and the wall budget is 60 s, so a run must stay well
// inside it. (The big 60-70 grids do not solve inside any affordable budget
// yet; burning the whole wall on them would time the run out and earn 0.)
const PROBE_WORK = 4000; // root probing per puzzle
const DFS_NODES = 2000; // search nodes per puzzle
const DFS_WORK = 60000; // line solves inside search per puzzle
const PLACEMENT_CAP = 256; // placements enumerated for one branch line

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) {
      row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Exact line solver. Scratch buffers are allocated once per puzzle and reused,
// so the hot loop allocates nothing.
// ---------------------------------------------------------------------------
class LineSolver {
  constructor(maxLen, maxBlocks) {
    const L = maxLen;
    const K = maxBlocks;
    this.fwd = new Uint8Array((K + 1) * (L + 1));
    this.bwd = new Uint8Array((K + 1) * (L + 2));
    this.prefE = new Int32Array(L + 1);
    this.prefF = new Int32Array(L + 1);
    this.canEmpty = new Uint8Array(L);
    this.fillDiff = new Int32Array(L + 1);
  }

  // Solve one line exactly: `line` (cells) against `clue`, writing the cells
  // every consistent arrangement agrees on into `out`. Answers false when no
  // arrangement fits (a contradiction).
  solve(line, clue, out) {
    const L = line.length;
    const k = clue.length;
    const { fwd, bwd, prefE, prefF, canEmpty, fillDiff } = this;
    // The DP tables are reused across calls and their border cells are not
    // all rewritten below (fwd[j * W1] and bwd[j * W2 + L] are never stored),
    // so they must start cleared: a stale 1 there would let a cell look
    // emptyable/fillable when it is not, and line solving would under-settle.
    fwd.fill(0);
    bwd.fill(0);
    prefE[0] = 0;
    prefF[0] = 0;
    for (let i = 0; i < L; i++) {
      prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
      prefF[i + 1] = prefF[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, b) => prefE[b] - prefE[a] === 0;
    const noFilled = (a, b) => prefF[b] - prefF[a] === 0;
    const W1 = L + 1;
    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
        const s = i - len;
        if (!ok && s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;
    const W2 = L + 2;
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2;
      const next = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }
    canEmpty.fill(0);
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
          canEmpty[c] = 1;
          break;
        }
      }
    }
    fillDiff.fill(0);
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      const prev = j * W1;
      const next = (j + 1) * W2;
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        if (!right) continue;
        fillDiff[s]++;
        fillDiff[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillDiff[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }
}

// ---------------------------------------------------------------------------
// Puzzle solver: line solving to a fixed point, probing, DFS.
// ---------------------------------------------------------------------------
class Solver {
  constructor(puzzle) {
    this.p = puzzle;
    const { width: W, height: H } = puzzle;
    this.W = W;
    this.H = H;
    let maxLen = Math.max(W, H);
    let maxBlocks = 0;
    for (const c of puzzle.rows) maxBlocks = Math.max(maxBlocks, c.length);
    for (const c of puzzle.cols) maxBlocks = Math.max(maxBlocks, c.length);
    this.ls = new LineSolver(maxLen, Math.max(maxBlocks, 1));
    this.rowBuf = new Int8Array(W);
    this.rowOut = new Int8Array(W);
    this.colBuf = new Int8Array(H);
    this.colOut = new Int8Array(H);
    this.work = 0;
    this.nodes = 0;
    this.out = false; // budget exhausted
  }

  // Line solving to a fixed point on `grid` (changed in place). Only the dirty
  // lines are visited; pass null for both to visit all lines. Returns
  // 'solved' | 'stuck' | 'contradiction' | 'budget'.
  lineSolve(grid, dirtyRows, dirtyCols, budget) {
    const { p, W, H, ls } = this;
    const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
    const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
    for (let more = true; more; ) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          this.rowBuf[x] = grid[y * W + x];
          if (this.rowBuf[x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > budget) return 'budget';
        if (!ls.solve(this.rowBuf, p.rows[y], this.rowOut)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (this.rowOut[x] !== this.rowBuf[x]) {
            grid[y * W + x] = this.rowOut[x];
            colDirty[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          this.colBuf[y] = grid[y * W + x];
          if (this.colBuf[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > budget) return 'budget';
        if (!ls.solve(this.colBuf, p.cols[x], this.colOut)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (this.colOut[y] !== this.colBuf[y]) {
            grid[y * W + x] = this.colOut[y];
            rowDirty[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN) return 'stuck';
    }
    return this.verify(grid) ? 'solved' : 'contradiction';
  }

  verify(grid) {
    const { p, W, H } = this;
    const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
    const clueOf = (cells) => {
      const out = [];
      let run = 0;
      for (const c of cells) {
        if (c === FILLED) run++;
        else if (run > 0) {
          out.push(run);
          run = 0;
        }
      }
      if (run > 0) out.push(run);
      return out;
    };
    for (let y = 0; y < H; y++) {
      if (!same(clueOf(grid.subarray(y * W, (y + 1) * W)), p.rows[y])) return false;
    }
    for (let x = 0; x < W; x++) {
      const col = [];
      for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
      if (!same(clueOf(col), p.cols[x])) return false;
    }
    return true;
  }

  // The unknown cell to branch on: the first unknown cell of the line with
  // the fewest unknown cells (rows first, then columns, lowest index wins).
  branchCell(grid) {
    const { W, H } = this;
    let best = -1;
    let bestCount = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      let first = -1;
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      if (n > 0 && n < bestCount) {
        bestCount = n;
        best = first;
      }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      let first = -1;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      if (n > 0 && n < bestCount) {
        bestCount = n;
        best = first;
      }
    }
    return best;
  }

  // Trial: copy the grid, set one cell, line-solve with only its row and
  // column dirty. Returns the settled copy and its status.
  trial(grid, cell, value, budget) {
    const g = grid.slice();
    g[cell] = value;
    const dr = new Uint8Array(this.H);
    const dc = new Uint8Array(this.W);
    dr[(cell / this.W) | 0] = 1;
    dc[cell % this.W] = 1;
    const status = this.lineSolve(g, dr, dc, budget);
    return { grid: g, status };
  }

  // Probing: try each unknown cell both ways (most constrained lines first);
  // a value that contradicts is ruled out, cells both trials agree on are set.
  // Runs until a full pass moves nothing or the work budget runs out. A trial
  // cut off by the budget is inconclusive, never evidence: probing stops then.
  probe(grid, budget) {
    const { W, H } = this;
    const startWork = this.work;
    let status = this.lineSolve(grid, null, null, startWork + budget);
    if (status !== 'stuck') return status;
    for (let moved = true; moved; ) {
      moved = false;
      // Order unknown cells by the smaller of their row/column unknown counts.
      const rowU = new Int32Array(H);
      const colU = new Int32Array(W);
      for (let y = 0; y < H; y++) {
        for (let x = 0; x < W; x++) {
          if (grid[y * W + x] === UNKNOWN) {
            rowU[y]++;
            colU[x]++;
          }
        }
      }
      const cells = [];
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN) {
          const y = (i / W) | 0;
          const x = i % W;
          cells.push([Math.min(rowU[y], colU[x]), y, x, i]);
        }
      }
      cells.sort((a, b) => a[0] - b[0] || a[1] - b[1] || a[2] - b[2]);
      for (const [, , , cell] of cells) {
        if (grid[cell] !== UNKNOWN) continue;
        if (this.work > startWork + budget) return 'stuck';
        const a = this.trial(grid, cell, FILLED, startWork + budget);
        if (a.status === 'budget') return 'stuck';
        if (a.status === 'solved') {
          grid.set(a.grid);
          return 'solved';
        }
        const b = this.trial(grid, cell, EMPTY, startWork + budget);
        if (b.status === 'budget') return 'stuck';
        if (this.work > startWork + budget) return 'stuck';
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        if (b.status === 'solved' && a.status === 'contradiction') {
          grid.set(b.grid);
          return 'solved';
        }
        let changed = false;
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          changed = true;
        } else if (b.status === 'contradiction') {
          grid.set(a.grid);
          changed = true;
        } else {
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
              grid[i] = a.grid[i];
              changed = true;
            }
          }
          if (changed) {
            const r = this.lineSolve(grid, null, null, startWork + budget);
            if (r === 'budget') return 'stuck';
            if (r !== 'stuck') return r;
          }
        }
        if (changed) moved = true;
      }
    }
    return 'stuck';
  }

  // All consistent placements of one line (full line states, FILLED/EMPTY),
  // in deterministic order, or null when there are at least `cap` of them.
  placements(line, clue, cap) {
    const L = line.length;
    const k = clue.length;
    const out = [];
    const cur = new Int8Array(L).fill(EMPTY);
    const rec = (j, pos) => {
      if (out.length >= cap) return;
      if (j === k) {
        for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
        out.push(cur.slice());
        return;
      }
      const len = clue[j];
      let minSuffix = 0;
      for (let t = j + 1; t < k; t++) minSuffix += clue[t] + 1;
      for (let s = pos; s + len + minSuffix <= L; s++) {
        let bad = false;
        for (let i = pos; i < s; i++) {
          if (line[i] === FILLED) {
            bad = true;
            break;
          }
        }
        if (bad) break;
        for (let i = s; i < s + len; i++) {
          if (line[i] === EMPTY) {
            bad = true;
            break;
          }
        }
        if (bad) continue;
        if (j < k - 1 && line[s + len] === FILLED) continue;
        for (let i = s; i < s + len; i++) cur[i] = FILLED;
        rec(j + 1, s + len + 1);
        for (let i = s; i < s + len; i++) cur[i] = EMPTY;
        if (out.length >= cap) return;
      }
    };
    rec(0, 0);
    return out.length >= cap ? null : out;
  }

  // The line (row or column) with the fewest unknown cells: {isRow, index}.
  branchLine(grid) {
    const { W, H } = this;
    let best = null;
    let bestCount = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0 && n < bestCount) {
        bestCount = n;
        best = { isRow: true, index: y };
      }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0 && n < bestCount) {
        bestCount = n;
        best = { isRow: false, index: x };
      }
    }
    return best;
  }

  // Depth-first search with line solving at every node. Branches on every
  // consistent placement of the most constrained line at once, which fixes a
  // whole line per branch; falls back to a single cell when a line has too
  // many placements to enumerate.
  dfs(grid, budget) {
    if (this.nodes++ > DFS_NODES || this.work > budget) {
      this.out = true;
      return null;
    }
    const status = this.lineSolve(grid, null, null, budget);
    if (status === 'solved') return grid;
    if (status !== 'stuck') {
      if (status === 'budget') this.out = true;
      return null;
    }
    const line = this.branchLine(grid);
    if (!line) return null;
    const { W, H } = this;
    let cells;
    let clue;
    if (line.isRow) {
      cells = grid.subarray(line.index * W, (line.index + 1) * W);
      clue = this.p.rows[line.index];
    } else {
      cells = new Int8Array(H);
      for (let y = 0; y < H; y++) cells[y] = grid[y * W + line.index];
      clue = this.p.cols[line.index];
    }
    const pls = this.placements(cells, clue, PLACEMENT_CAP);
    if (pls) {
      for (const pl of pls) {
        const g = grid.slice();
        if (line.isRow) {
          for (let x = 0; x < W; x++) g[line.index * W + x] = pl[x];
        } else {
          for (let y = 0; y < H; y++) g[y * W + line.index] = pl[y];
        }
        const found = this.dfs(g, budget);
        if (found) return found;
        if (this.out) return null;
      }
      return null;
    }
    const cell = this.branchCell(grid);
    if (cell < 0) return null;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const found = this.dfs(g, budget);
      if (found) return found;
      if (this.out) return null;
    }
    return null;
  }

  solve() {
    const grid = new Int8Array(this.W * this.H);
    const r0 = this.lineSolve(grid, null, null, Infinity);
    if (r0 === 'solved') return grid;
    if (r0 === 'contradiction') return grid; // cannot happen: a solution exists
    const rp = this.probe(grid, PROBE_WORK);
    if (rp === 'solved') return grid;
    const startWork = this.work;
    const found = this.dfs(grid, startWork + DFS_WORK);
    if (found) return found;
    return grid; // partial: unknown cells are written as '.'
  }
}

for (const id of readdirSync(INPUT).sort()) {
  const puzzle = readPuzzle(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'));
  const solver = new Solver(puzzle);
  const grid = solver.solve();
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), gridText(puzzle, grid));
}
