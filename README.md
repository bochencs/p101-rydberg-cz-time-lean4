# Frontier 101 · Global time bound for a Rydberg CZ gate

**`P101.Gate.time_gt`** proves `38 / 5 < T * bound` over the reals for every exact CZ gate in the two-sector perfect-blockade model. Equality is excluded. The only hypothesis is `P101.Gate first second T bound drive det`, defined in `P101/Dynamics.lean`. The certificate is a theorem, not an input to the gate statement.

The sector amplitudes are absolutely continuous on the physical interval. Both sectors start in the ground state and obey the same complex drive and real detuning almost everywhere, with couplings 1 and √2. The drive norm is bounded almost everywhere. The endpoint is `(p,0,−p²,0)` for any unit complex `p`. No pulse symmetry, partition of the control, optimality condition, or positive lower bound on its magnitude is imposed. The sphere identities are proved from the equations. A positive rescaling of the clock handles every shorter duration, including a zero drive bound.

## Reproduce

Use Lean 4.35.0 and Mathlib v4.35.0 as pinned. With the dependencies installed and their build cache available, run from this directory:

```sh
shasum -a 256 -c SHA256SUMS
python3 -B verify.py
export LEAN_NUM_THREADS=4 LAKE_JOBS=4
lake build
lake env lean P101.lean
lake env leanchecker --verbose P101
```

The standard-library Python 3.9+ verifier audits the file inventory, source restrictions, axiom reports and replay coverage, then independently expands the integer factors as **ordered** Gram pairs and checks both rational endpoints at every node. It does not run Lean or replace kernel replay. Local `.git` and `.lake` metadata and the optional `trace/verification.jsonl` are outside the inventory. The build itself needs no Python, data downloads beyond the pinned dependencies, numerical solver, or external certificate reader. All integer literals are in Lean source. `lean_verification_output.txt` records the build summary, direct axiom reports and replay.

To typeset the paper, run `pdflatex -halt-on-error main.tex` twice in a separate copy so that intermediate files do not change the inventory.

## Proof map

| Source | Role |
| --- | --- |
| `P101/Dynamics.lean` | Physical ODE, conservation laws, absolutely continuous transport, `Gate.ofMesh` |
| `P101/Gauge.lean`, `P101/Transport.lean` | Closed drive disk, detuning, reflection of a half-time mesh |
| `P101/Cubic.lean`, `P101/HJB.lean` | Degree elevation, Bernstein inequality, interpolation of the two coupling bounds |
| `P101/CertificateData.lean`, `P101/NodeSymmetry.lean` | 181 storage rows, charge checks, initial value and terminal oddness |
| `P101/Storage.lean`, `P101/Spheres.lean` | Product-rule derivative and sphere identities |
| `P101/SOS.lean`, `P101/Route.lean`, `P101/Lookup.lean` | Squared-norm expansion and checked routing into 83 real words |
| `P101/Gram/`, `P101/Nodes/` | Thirty groups of eight nodes each; 1,440 Gram blocks and 480 rational inequalities |
| `P101/Checker.lean`, `P101/Residual.lean` | Integer predicate and proof of its real inequality |
| `P101/Conclusion.lean` | Sixty adjacent cells, strict separation and `Gate.time_gt` |
| `P101.lean` | Axiom reports for every public theorem |

## Provenance and changes

Accepted Frontier Problem 101 solution **#905**, *A half-time polynomial separator for the Rydberg CZ gate*, supplies the scientific proof, mesh, storage coefficients and integer square factors. Accepted Frontier Problem 73 formalization **#944** supplies the starting Lean infrastructure for absolutely continuous transport, cubic cells, word reduction, sharded Gram proofs and literal elaboration. This package adapts those proofs to elapsed time and two unscaled spinors. The paper `main.pdf` describes the correspondence.

The formalization checks the two neighboring rationals bracketing √2 and uses a uniform derivative allowance of `4/10000` after storage normalization. This gives a half-time margin of `1369782554714926219264 / 10^24`, smaller than the integrated margin in #905 but strictly positive. The resulting time bound is unchanged.
