# Simultaneous rectangle covers for complements of bounded-degree relations

**Keita Yamamoto** · Preprint v1.1.0 · Archive v1.1.1 · Not peer reviewed

[Read the paper (PDF)](paper/main.pdf) · [Version DOI 10.5281/zenodo.25838034](https://doi.org/10.5281/zenodo.25838034) · [LaTeX source](paper/main.tex)

## In plain words

Imagine a square grid with one forbidden cell in each row and each column. You
can cover the other cells with rectangles. A rectangle may use any set of rows
and any set of columns, even if they are far apart.

You have to write down two lists in advance, one of row sets and one of column
sets. Once you see the forbidden cells, you can choose which sets to pair.
How short can you make the two lists if they must work for every placement
of the forbidden cells?

## Results

For an $n$-by-$n$ grid, the minimum size of the larger list is
$\Theta_\Delta(n^{2/3})$. This holds for $n\ge 2$ and fixed integer
$\Delta\ge 1$ whenever the family includes every permutation and allows at
most $\Delta$ forbidden cells in each row and column. Optimizing each cut
of the three-part input separately takes only $\Theta_\Delta(\log n)$
labels per cut. These quantities count labels. Section 2 gives the
corresponding bit lengths and explains why counting pairs of labels
gives a weaker lower bound on the larger list.

The key step in Section 3 constructs **one permutation** that leaves a chosen
cell available yet puts a forbidden cell in every candidate rectangle
containing it. Section 4 applies separating codes to give an upper bound
that works even for families missing some permutations.

Section 5 studies nondeterministic finite automata (NFAs) recognizing
$\{xPy\mid y\ne P(x)\}$. Each permutation is a single letter. The alphabet
has $2n+n!$ letters and varies with $n$. The minimum total size is
$\Theta(n^{2/3})$. Condition (7) restricts the right letters that an individual
state can accept after a permutation. Under this condition, the union of
states reachable immediately after a left letter has size at least $n$.
The ratio of restricted to unrestricted minimum total sizes is therefore
$\Omega(n^{1/3})$.

At $n=262\,144$, one unrestricted machine uses at most **73,730 states**
in total. We do not determine the exact unrestricted minimum.
Section 5.3 now compares this bound with the bitmap construction in
[Duarte et al., CIAA 2024, Section 5](https://link.springer.com/chapter/10.1007/978-3-031-71112-1_9#Sec6).
Its candidate restriction requires **at least 262,144 states at rank 2**
before any transitions are chosen. This gives a counterexample to the
claim of minimality among all NFAs in Lemma 8 and Theorem 3. It leaves
recognition (Lemma 7) and optimality within the restricted class untouched.
Section 5.3 treats the author manuscript separately and explains the
additional assumptions needed for arXiv v2.

## Verification

The [Lean project](lean/) proves the cubic inequalities for simultaneous
width. It also checks the finite NFA bounds on total states at $n=262\,144$
and two sufficient conditions for (7) at that size. The proofs for
individual cuts, real powers, the general NFA comparison and the ratio
are by hand. The candidate count and the comparison with the three
texts are also outside Lean. The [reproduction guide](REPRODUCE.md) maps
the results to the precise Lean statements and lists the remaining checks.

## AI use

AI agents contributed to the mathematical arguments, Lean formalization,
literature comparisons, drafting and checks. Codex assisted with editing
and reproduction. AI reviews are internal checks. This preprint has not
undergone academic peer review.

## Files and citation

- [Reproduction guide](REPRODUCE.md), [PDF build script](build_paper.py) and
  [checksums](SHA256SUMS)
- [Citation metadata](CITATION.cff) and [release history](https://github.com/family36/simultaneous-rectangle-covers/releases)
- [License](LICENSE) covering the paper and documentation under CC BY 4.0
  and the code under MIT

Please cite Keita Yamamoto, *Simultaneous rectangle covers for complements
of bounded-degree relations*, preprint v1.1.0, archived as v1.1.1,
Zenodo (2026). [https://doi.org/10.5281/zenodo.25838034](https://doi.org/10.5281/zenodo.25838034)

The archive adds Zenodo and citation metadata. The PDF, LaTeX source,
Lean proofs and reproduction instructions are unchanged.
