# Reproducing the paper and proofs

Use a fresh copy of the distribution, with LF line endings for text files.
Start in its top directory. Stop if any command fails. On Windows a short
working path helps with the nested dependency directories.

## Check the distribution

With GNU coreutils (available in Git Bash on Windows), run

```sh
sha256sum -c SHA256SUMS
```

Every entry should report `OK`. The list covers every distributed file
except the checksum list itself.

## Rebuild the PDF

Use Python 3.10 or newer, a full TeX Live installation with pdfLaTeX and
the New PX fonts, and Poppler's `pdftotext` and `pdffonts` on the search
path. The build uses only the Python standard library. The supplied PDF
was built using Python 3.13 and TeX Live 2026 (pdfTeX 1.40.29).

```sh
python -IB -X utf8 build_paper.py replay
```

The script requires a new output directory, here `build/replay/`.
Choose a new name for another run. It builds [the source](paper/main.tex)
with shell escape disabled until the auxiliary files stabilize. The
bibliography is part of the source. The script checks the final log for
warnings, unresolved references, missing characters and overfull boxes.
It also checks text extraction and font embedding and prints the PDF hash.

Compare `build/replay/main.pdf` with [the supplied PDF](paper/main.pdf)
and its hash in [SHA256SUMS](SHA256SUMS). The script fixes the PDF timestamp
and derives its identifier from the source. Differences in TeX packages
or fonts can still change the bytes. Check the rendering of all nine
pages, especially the displays, if the hashes differ.

## Check the Lean proofs

Install Git and Lean's toolchain manager `elan` with Lake. The
[toolchain](lean/lean-toolchain) selects Lean 4.36.0.
The [Lake configuration](lean/lakefile.toml) pins Mathlib to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Keep the [manifest](lean/lake-manifest.json) to use the exact transitive
revisions. The first run needs access to GitHub and the Mathlib cache.

```sh
cd lean
lake --version
lake env lean --version
lake exe cache get Mathlib.Computability.NFA Mathlib.FieldTheory.Finite.GaloisField Mathlib.Analysis.Complex.Exponential Mathlib.Algebra.Order.BigOperators.Expect Mathlib.Algebra.BigOperators.Field
lake build
```

The long command fetches compiled external dependencies for the indicated
imports. Lake builds any missing modules. The default target includes all
28 proof files. Start without a local `lean/.lake/build` directory so that
all 28 are compiled from source. The project uses traditional Lean imports
and sets `allowNonModules` for that syntax. You can limit concurrency by
setting the environment variable `LEAN_NUM_THREADS` to `2` before the build.

Check that the build succeeds and that the 28 corresponding `.olean` files
exist in `.lake/build/lib/lean/` under `lean/`. The sources contain
`#check` and `#print axioms` commands. Inspect the reported hypotheses and
conclusions. The six theorems below use only members of the set
`propext`, `Classical.choice`, `Quot.sound`. A successful build relies
on Lean, Mathlib and the external dependencies.

| Lean theorem | What it checks |
| --- | --- |
| [GL.jointWidth](lean/UpperFinal.lean) | For both sides numbered by the same finite type, a family containing all permutations and satisfying the two degree bounds has a rule of width at most $B$. It proves $B^3\le(64\Delta^2(\Delta+1)^2)^3 n^2$ and $n^2 < (8k)^3$ for every correct rule of width $k$. |
| [GL.upperWidth](lean/UpperBuild.lean) | A single rule works for every relation satisfying the two degree bounds. No assumption about the presence of all permutations is needed for this construction. |
| [DGap.separation](lean/DSeparation.lean) | One NFA with at most 73,730 states recognizes the language on all words. Every correct restricted NFA has at least 262,144 states in total. |
| [DGap.lower_identity](lean/DLower.lean) | The total-state lower bound needs the restriction only at the identity. The proof selects states just after the first letter. |
| [DGap.restricted_of_exact](lean/DCover.lean) | Original or zero pieces, faithful final edges and exact union over all actual successors imply (7). |
| [DGap.restricted_of_witness](lean/DCover.lean) | Given correct recognition and faithful final edges, a witnessing subfamily of actual successors suffices for an original piece. Zero pieces must have no successors. |

Here $B=\max\{(\Delta+1)q^2,Q^2\}$, with $q,Q$ as in Theorem 1.
See [the definitions](lean/UpperDefs.lean) for the integer rounding
conditions. All four NFA statements above use
[the fixed type](lean/DModel.lean) `Fin 262144`. The proof works with
permutations symbolically and does not enumerate the alphabet.

## What to check by hand

- Section 2 counts labels at each separate cut and derives the bit and
  product estimates. For Theorem 1, minimize over the nonempty set of
  attainable natural widths and take real cube roots of the Lean bounds.
- Section 5 gives the two simulations for arbitrary $n$, constructs a
  restricted NFA, and injects the left letters into the union of reachable
  states in Corollary 4. The ratio uses the unrestricted **upper** bound.
- For the example, $64^3=262\,144$ and
  $1+2\cdot64^2+256^2+1=73\,730$. Filling empty transitions with a
  rejecting sink adds one state. The general argument and this completion
  are outside the formal statements.
- For Section 5.3, check the [published definition of minimality](https://link.springer.com/chapter/10.1007/978-3-031-71112-1_9#Sec2)
  and [Lemma 1 and the nonzero blocks](https://link.springer.com/chapter/10.1007/978-3-031-71112-1_9#Sec3).
  In [Section 5](https://link.springer.com/chapter/10.1007/978-3-031-71112-1_9#Sec6),
  compare the cover definition and the construction between Example 7 and
  Lemma 7 with Section 5.2 of this paper. At rank 2, choose one exact
  subfamily for each quotient. Check that distinct quotients cannot share
  a nonzero candidate and that each selected candidate counts as a state.
  This count needs no equality between a piece and the union over **all**
  actual successors. Compare the resulting bound with Lemma 8 and the
  minimality part of Theorem 3. Check the author manuscript and arXiv v2
  separately using the locations in Section 5.3. Lean checks the two
  conditional implications about edges above. The count and the readings
  of the sources are by hand.
