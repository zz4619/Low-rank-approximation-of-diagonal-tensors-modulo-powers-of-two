# Low-rank approximation of diagonal tensors modulo powers of two

Lean companion to *Low-rank approximation of diagonal tensors modulo powers of two* (15 December 2026). The first-page footnote describes human direction and AI use.

The paper asks how accurately a low-rank tensor with dyadic entries can represent a diagonal tensor when arbitrary multiples of a power of two may be added to each entry. This repository verifies selected algebraic steps and one explicit rank-one approximation. The general error law is proved in the manuscript.

Start with [the finite witness](TraceProofs/Certificate.lean) for the numerical bounds, [the lifting argument](TraceProofs/Lift.lean) for the modular root, or [the trace identities](TraceProofs/Residue.lean) for the factorization. The Python checker can reproduce the witness errors without a Lean installation.

## Reproduce the checks

The package pins Lean 4.36.0. It uses Lean's standard library and has no external Lake dependencies. The check script also needs a POSIX shell and Python 3.9 or newer with the standard library. With this toolchain already installed and on the search path, the checks work offline.

```sh
./check.sh
./check.sh --examples
```

The first command builds the library, checks the axiom reports in `Audit.lean`, replays the six compiled modules with `leanchecker`, compares the Lean data with the JSON witness and verifies all 512 entries independently in Python. The second command also constructs twelve small examples with a total of 3,746 entries. Use `sh check.sh` if an unzip utility drops executable permissions.

For just the Lean proofs, run the following in the directory containing `lakefile.toml`.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker TraceProofs
```

Use `import TraceProofs` in another Lean file. The namespace is `DyadicTrace`. The file `Audit.lean` lists all 16 audited theorem names. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. The four numerical declarations about nonvanishing, both intervals and the omitted label use kernel reduction and report no axioms.

## Guide to the statements

| Paper | Module under TraceProofs | Verified content |
| --- | --- | --- |
| Proposition 2.2 | Budget | `minorBudget` gives the integer inequality on exponents for a term of the minor expansion. Rearrangement avoids truncated subtraction. |
| Lemma 3.1 | Lift | `cheb_step` and `odd_step` give finite differences of the specified polynomials. `lifted_root` proves existence of an even root modulo every positive power of two. |
| Lemma 3.3 | Residue | `divided` derives the evaluation identity from two factorizations in an ambient commutative ring. `stable` and `eigen` describe multiplication on the residue subgroup. |
| Lemma 4.1 | Residue | `collision` subtracts two specified representatives. The box selection and coordinate bounds are on paper. |
| Theorem 5.1 | Residue | `word` handles lists of any length, including repetitions. `traceBlock` gives the divisibility identity after applying an integer-linear form and clearing denominators. |
| Appendix A | Center | `realize` converts the centered distance into an explicit integer correction, assuming a positive modulus and target at most that modulus. |
| Appendix A | Data and Certificate | The actual scalar and vector, `entry_realized`, `witness_nonzero`, `block_error`, `full_error` and `omitted_label`. |

In `Residue` the ring class is `Lean.Grind.CommRing`. For the paper's application of `divided`, the ambient ring is the field, and membership of the divided difference in the order is proved on paper. Apply the later lemmas in the order itself. The identity required for every ring element and the linearity of the trace are explicit inputs to `traceBlock`. The integer exponent calculation assumes the row counts have already been bounded using ranks.

The companion does not formalize the irreducibility and real-root arguments, order closure, box counting, norm estimates, determinant expansion, limiting theorem or planar pricing. In particular the full-price result retains the separate hypothesis (H).

## Exact witness

The data in `examples/boundary.json` specify a scalar and eight coordinates for the rank-one numerator at order 3, with q = 512 and d = 3584. The Lean indices start at zero. The last vector entry vanishes, so the only new error outside the first seven labels is the eighth diagonal entry. The inequality checks square the decimal endpoints and clear all denominators.

```text
0.014747233 < seven-label relative error < 0.014747234
0.353822406 < eight-label relative error < 0.353822408
```

The scripts can be used without Lean. The first three commands below are read-only. The last two regenerate the witness in a separate file and compare it to the supplied one. Regeneration requires more time than verification.

```sh
python3 -B examples/check_boundary.py
python3 -B examples/render_data.py
python3 -B examples/construct.py
python3 -B examples/construct.py --generate
cmp examples/regenerated.json examples/boundary.json
```

The search in `construct.py` uses rational lattice reduction, decimal root estimates and rounding to find candidate coefficients. Its divisibility and squared error checks use integers and exact fractions. The Lean certificate and `check_boundary.py` use the stored integers directly. The explicit opt-in flag `--write` in `render_data.py` regenerates the Lean data module after an intentional change to the JSON file.
