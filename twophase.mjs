// Herbert Kociemba's two-phase algorithm for the 3x3x3 cube, implemented here
// from the algorithm's description: phase 1 brings the cube into the subgroup
// <U, D, R2, F2, L2, B2> (every edge and corner oriented, the four middle-slice
// edges inside the middle slice); phase 2 solves it from there with the ten
// moves of that subgroup. The search is iterative deepening with pruning
// tables, and it keeps the shortest solution it finds within a fixed budget of
// search nodes, so two runs always answer the same way: it counts nodes, never
// the clock.
//
//   initTables()                                  builds the tables once
//   solve(cube, {maxLength, nodes})              {moves, nodes}: the shortest
//                                                 solution found within
//                                                 maxLength moves and `nodes`
//                                                 search nodes; moves null
//                                                 when none fits maxLength
//
// Coordinates (Kociemba's): twist is the orientation of the first seven
// corners (3^7), flip the orientation of the first eleven edges (2^11),
// FRtoBR the placing of the four middle-slice edges (11880), URFtoDLF the
// placing of the first six corners (20160), URtoDF the placing of the first
// six edges (20160), URtoUL / UBtoDF the placing of three edges each (1320).
// Slice 1 is FRtoBR / 24 (the placing of the slice, 495); slice 2 is
// FRtoBR % 24 (its permutation, 24).

import { Cube } from './cube.mjs';

// ---------------------------------------------------------------- small tools

const binom = (n, k) => {
  if (n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) {
    s *= i;
    s /= j;
  }
  return s;
};
const fact = (n) => {
  let r = 1;
  for (let i = 2; i <= n; i++) r *= i;
  return r;
};
const shiftLeft = (a, l, r) => {
  const t = a[l];
  for (let i = l; i < r; i++) a[i] = a[i + 1];
  a[r] = t;
};
const shiftRight = (a, l, r) => {
  const t = a[r];
  for (let i = r; i > l; i--) a[i] = a[i - 1];
  a[l] = t;
};

// ---------------------------------------------------------------- coordinates

// The index of a placing of some of the cubies: a combination part (which
// places hold them) times the permutations of them, plus a permutation part.
// `corners` picks corners or edges; `start..end` the cubies counted; `fromEnd`
// counts the combination from the far end (used for the slice edges, so that
// inside the subgroup the placing part is 0 and the index is the permutation).
function permCoord(corners, start, end, fromEnd = false) {
  const span = end - start; // cubies counted, minus one
  const perms = fact(span + 1); // permutations of them
  const total = corners ? 7 : 11; // last place index
  const field = corners ? 'cp' : 'ep';
  const ours = new Array(span + 1).fill(0);
  return {
    set(cube, index) {
      for (let i = 0; i <= span; i++) ours[i] = i + start;
      let b = index % perms;
      let a = (index / perms) | 0;
      const perm = cube[field];
      for (let i = 0; i <= total; i++) perm[i] = -1;
      for (let j = 1; j <= span; j++) {
        let k = b % (j + 1);
        b = (b / (j + 1)) | 0;
        while (k > 0) {
          shiftRight(ours, 0, j);
          k--;
        }
      }
      let x = span;
      if (fromEnd) {
        for (let j = 0; j <= total; j++) {
          const c = binom(total - j, x + 1);
          if (a - c >= 0) {
            perm[j] = ours[span - x];
            a -= c;
            x--;
          }
        }
      } else {
        for (let j = total; j >= 0; j--) {
          const c = binom(j, x + 1);
          if (a - c >= 0) {
            perm[j] = ours[x];
            a -= c;
            x--;
          }
        }
      }
      return cube;
    },
    get(cube) {
      const perm = cube[field];
      for (let i = 0; i <= span; i++) ours[i] = -1;
      let a = 0;
      let b = 0;
      let x = 0;
      if (fromEnd) {
        for (let j = total; j >= 0; j--) {
          if (start <= perm[j] && perm[j] <= end) {
            a += binom(total - j, x + 1);
            ours[span - x] = perm[j];
            x++;
          }
        }
      } else {
        for (let j = 0; j <= total; j++) {
          if (start <= perm[j] && perm[j] <= end) {
            a += binom(j, x + 1);
            ours[x] = perm[j];
            x++;
          }
        }
      }
      for (let j = span; j >= 0; j--) {
        let k = 0;
        while (ours[j] !== start + j) {
          shiftLeft(ours, 0, j);
          k++;
        }
        b = (j + 1) * b + k;
      }
      return a * perms + b;
    },
  };
}

const COORD = {
  // Corner orientation of the first seven corners, base 3; the eighth follows.
  twist: {
    set(cube, v) {
      let parity = 0;
      for (let i = 6; i >= 0; i--) {
        const o = v % 3;
        v = (v / 3) | 0;
        cube.co[i] = o;
        parity += o;
      }
      cube.co[7] = (3 - (parity % 3)) % 3;
      return cube;
    },
    get(cube) {
      let v = 0;
      for (let i = 0; i <= 6; i++) v = 3 * v + cube.co[i];
      return v;
    },
  },
  // Edge orientation of the first eleven edges, base 2; the twelfth follows.
  flip: {
    set(cube, v) {
      let parity = 0;
      for (let i = 10; i >= 0; i--) {
        const o = v % 2;
        v = (v / 2) | 0;
        cube.eo[i] = o;
        parity += o;
      }
      cube.eo[11] = (2 - (parity % 2)) % 2;
      return cube;
    },
    get(cube) {
      let v = 0;
      for (let i = 0; i <= 10; i++) v = 2 * v + cube.eo[i];
      return v;
    },
  },
  URFtoDLF: permCoord(true, 0, 5),
  URtoUL: permCoord(false, 0, 2),
  UBtoDF: permCoord(false, 3, 5),
  URtoDF: permCoord(false, 0, 5),
  FRtoBR: permCoord(false, 8, 11, true),
};

// Parity (even/odd) of the corner permutation.
const cornerParity = (cube) => {
  let s = 0;
  for (let i = 7; i >= 1; i--)
    for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
};

// ---------------------------------------------------------------- tables

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_FRtoBR = 11880;
const N_SLICE = 495; // placing of the middle-slice edges (FRtoBR / 24)
const N_SLICE_PERM = 24; // their permutation (FRtoBR % 24)
const N_URFtoDLF = 20160;
const N_URtoDF = 20160;

// How a quarter turn changes corner parity, by the parity before it.
const PARITY_AFTER = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];

// Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IS_MOVE2 = new Uint8Array(18);
for (const m of MOVES2) IS_MOVE2[m] = 1;

// Moves allowed after a move of face `last`: never the same face twice, and
// opposite faces only in the order U then D, R then L, F then B. `last` 6
// means no move yet.
const after = (moves) =>
  Array.from({ length: 7 }, (_, last) => {
    const out = [];
    for (const m of moves) {
      const face = (m / 3) | 0;
      if (last === 6 || (face !== last && face !== last - 3)) out.push(m);
    }
    return Int8Array.from(out);
  });
const ALL18 = Array.from({ length: 18 }, (_, m) => m);
const NEXT1 = after(ALL18);
const NEXT2 = after(MOVES2);

const T = {};

// The move table of one coordinate: table[i * 18 + m] is the coordinate after
// move m of the cube whose coordinate is i. Built by setting a cube to each
// coordinate and turning it: four quarter turns of a face return it, so each
// face's three powers come out of one run of turns.
function buildMoveTable(coord, size) {
  const table = new Int32Array(size * 18);
  const cube = new Cube();
  for (let i = 0; i < size; i++) {
    COORD[coord].set(cube, i);
    for (let face = 0; face < 6; face++) {
      for (let k = 0; k < 3; k++) {
        cube.turn(face * 3);
        table[i * 18 + face * 3 + k] = COORD[coord].get(cube);
      }
      cube.turn(face * 3);
    }
  }
  return table;
}

// A pruning table by breadth-first search from 0: table[i] is the fewest
// moves from `moves` that reach i, 255 where unreached (none are, here).
function buildPruningTable(size, moves, next) {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  let done = 1;
  for (let depth = 0; done < size; depth++) {
    for (let i = 0; i < size; i++) {
      if (table[i] !== depth) continue;
      for (const m of moves) {
        const j = next(i, m);
        if (table[j] === 255) {
          table[j] = depth + 1;
          done++;
        }
      }
    }
  }
  return table;
}

// Build every table once. Takes about a second; the tables are small
// (a few MB) and the repository stays free of them.
export function initTables() {
  if (T.ready) return;
  T.twist = buildMoveTable('twist', N_TWIST);
  T.flip = buildMoveTable('flip', N_FLIP);
  T.FRtoBR = buildMoveTable('FRtoBR', N_FRtoBR);
  T.URFtoDLF = buildMoveTable('URFtoDLF', N_URFtoDLF);
  T.URtoDF = buildMoveTable('URtoDF', N_URtoDF);
  T.URtoUL = buildMoveTable('URtoUL', 1320);
  T.UBtoDF = buildMoveTable('UBtoDF', 1320);

  // Merging the two three-edge coordinates into the six-edge one, inside the
  // subgroup: there the six edges sit on the eight U/D places, so each
  // three-edge coordinate only ranges over C(8,3) * 3! = 336 values.
  T.merge = new Int32Array(336 * 336);
  const a = new Cube();
  const b = new Cube();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      COORD.URtoUL.set(a, x);
      COORD.UBtoDF.set(b, y);
      let bad = false;
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) {
            bad = true;
            break;
          }
          b.ep[i] = a.ep[i];
        }
      }
      T.merge[x * 336 + y] = bad ? -1 : COORD.URtoDF.get(b);
    }
  }

  // Phase 1 pruning: slice placing with twist, and with flip.
  T.sliceTwist = buildPruningTable(N_SLICE * N_TWIST, ALL18, (i, m) => {
    const slice = i % N_SLICE;
    const twist = (i / N_SLICE) | 0;
    return (
      T.twist[twist * 18 + m] * N_SLICE +
      ((T.FRtoBR[slice * N_SLICE_PERM * 18 + m] / N_SLICE_PERM) | 0)
    );
  });
  T.sliceFlip = buildPruningTable(N_SLICE * N_FLIP, ALL18, (i, m) => {
    const slice = i % N_SLICE;
    const flip = (i / N_SLICE) | 0;
    return (
      T.flip[flip * 18 + m] * N_SLICE +
      ((T.FRtoBR[slice * N_SLICE_PERM * 18 + m] / N_SLICE_PERM) | 0)
    );
  });
  // Phase 2 pruning: corner and edge placing with slice permutation and
  // parity. Inside the subgroup the slice placing is fixed, so the FRtoBR
  // coordinate there is just its permutation (0..23).
  const phase2Next = (permTable) => (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE_PERM;
    const c = (i / 2 / N_SLICE_PERM) | 0;
    return (
      (permTable[c * 18 + m] * N_SLICE_PERM + T.FRtoBR[slice * 18 + m]) * 2 +
      PARITY_AFTER[parity][m]
    );
  };
  T.sliceURFtoDLFParity = buildPruningTable(
    N_SLICE_PERM * N_URFtoDLF * 2,
    MOVES2,
    phase2Next(T.URFtoDLF),
  );
  T.sliceURtoDFParity = buildPruningTable(
    N_SLICE_PERM * N_URtoDF * 2,
    MOVES2,
    phase2Next(T.URtoDF),
  );
  T.ready = true;
}

// ---------------------------------------------------------------- the search

// The shortest solution of `cube` the search finds within `maxLength` moves
// and `nodes` search nodes: phase 1 by iterative deepening into the subgroup,
// then for each phase-1 sequence phase 2 inside the moves left. It returns
// {moves, nodes}; moves is null when no solution fits maxLength.
export function solve(cube, { maxLength = 22, nodes = 10000000 } = {}) {
  initTables();
  const flip0 = COORD.flip.get(cube);
  const twist0 = COORD.twist.get(cube);
  const frtobr0 = COORD.FRtoBR.get(cube);
  const slice0 = (frtobr0 / N_SLICE_PERM) | 0;
  const parity0 = cornerParity(cube);
  const urftodlf0 = COORD.URFtoDLF.get(cube);
  const urtoul0 = COORD.URtoUL.get(cube);
  const ubtodf0 = COORD.UBtoDF.get(cube);

  const path = new Int8Array(64);
  let best = null;
  let bestLen = maxLength + 1;
  let spent = 0;
  let stop = false;

  // Lower bounds on the moves still needed: phase 1 from flip/twist/slice,
  // phase 2 from the two permutation coordinates.
  const dist1 = (flip, twist, slice) =>
    Math.max(
      T.sliceFlip[N_SLICE * flip + slice],
      T.sliceTwist[N_SLICE * twist + slice],
    );
  const dist2 = (urtodf, urftodlf, frtobr, parity) =>
    Math.max(
      T.sliceURtoDFParity[(N_SLICE_PERM * urtodf + frtobr) * 2 + parity],
      T.sliceURFtoDLFParity[(N_SLICE_PERM * urftodlf + frtobr) * 2 + parity],
    );

  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, last) {
    if (++spent > nodes) {
      stop = true;
      return false;
    }
    if (togo === 0) return dist2(urtodf, urftodlf, frtobr, parity) === 0;
    if (dist2(urtodf, urftodlf, frtobr, parity) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (
        phase2(
          depth + 1,
          togo - 1,
          T.URtoDF[urtodf * 18 + m],
          T.URFtoDLF[urftodlf * 18 + m],
          T.FRtoBR[frtobr * 18 + m],
          PARITY_AFTER[parity][m],
          (m / 3) | 0,
        )
      )
        return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    let urftodlf = urftodlf0;
    let frtobr = frtobr0;
    let parity = parity0;
    let urtoul = urtoul0;
    let ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = T.URFtoDLF[urftodlf * 18 + m];
      frtobr = T.FRtoBR[frtobr * 18 + m];
      parity = PARITY_AFTER[parity][m];
      urtoul = T.URtoUL[urtoul * 18 + m];
      ubtodf = T.UBtoDF[ubtodf * 18 + m];
    }
    const urtodf = T.merge[urtoul * 336 + ubtodf];
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(urtodf, urftodlf, frtobr, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, last) {
    if (++spent > nodes) {
      stop = true;
      return;
    }
    if (togo === 0) {
      if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IS_MOVE2[path[depth - 1]]))
        startPhase2(depth);
      return;
    }
    if (dist1(flip, twist, slice) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(
        depth + 1,
        togo - 1,
        T.flip[flip * 18 + m],
        T.twist[twist * 18 + m],
        (T.FRtoBR[slice * N_SLICE_PERM * 18 + m] / N_SLICE_PERM) | 0,
        (m / 3) | 0,
      );
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++)
    phase1(0, d1, flip0, twist0, slice0, 6);
  return { moves: best, nodes: Math.min(spent, nodes) };
}
