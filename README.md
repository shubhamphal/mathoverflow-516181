# Non-Constructible Locally Constructible Simplicial 3-Balls Without Interior Vertices

This repository contains a complete, self-contained Lean 4 (`v4.35.0-rc2` /
Mathlib) negative resolution of MathOverflow Question 516181 (*"Are locally
constructible 3-balls without interior vertices constructible?"*, posed by
Sergiu Alexandru Bisceanu on October 19, 2026), together with a companion
32-page AMS LaTeX paper (`paper/mathoverflow_516181.tex` and
`paper/mathoverflow_516181.pdf`).

## Main Results

Let $B$ be a finite simplicial $3$-ball whose vertices all lie on its boundary
$\partial B$, and suppose $B \searrow \partial B \setminus \{\sigma\}$ via a
finite sequence of elementary simplicial collapses for some boundary triangle
$\sigma$ (with the proper faces of $\sigma$ retained; equivalently, by Corollary
3.12 of Benedetti and Ziegler (2011), $B$ is a locally constructible $3$-ball
without interior vertices). MathOverflow Question 516181 asks whether $B$ must
be constructible, a problem left open after Remark 3.22 of Benedetti and Ziegler
(2011) identified a gap in Lemma 2 of Hachimori (1999). We resolve this question
in the negative and establish the complete picture across constructibility
notions, vertex counts, and dimensions:

1. **Shellable $16$-vertex parent ball, single type-(ii) gluing to the
   $15$-vertex counterexample, and refutation of Hachimori's Lemma 2**
   (`parentBall16_counterexampleBall15_typeIIGluing` at `#L6702`,
   `counterexampleBall15_isSimplicialBall` at `#L6950`, `parentBall16_fVector`
   at `#L6976`, `counterexampleBall15_fVector` at `#L6993`,
   `parentBall16_hasNoInteriorVertices` at `#L7009`,
   `counterexampleBall15_hasNoInteriorVertices` at `#L7013`,
   `parentBall16_shellable` at `#L7018`, `parentBall16_constructible` at
   `#L7021`, `parentBall16_hochsterConstructible` at `#L7024`,
   `parentBall16_isSimplicialBall` at `#L7028`,
   `parentBall16_isCombinatorialThreeBall` at `#L7180`,
   `counterexampleBall15_isCombinatorialThreeBall` at `#L7184`,
   `counterexampleBall15_collapses_all_boundaryFacets` at `#L7334`,
   `hachimori_lemma2_counterexample` at `#L7708`, and
   `mathoverflow_516181_false` at `#L7723`): we construct an explicit shellable
   (hence constructible) topological and combinatorial $3$-ball $B'_{16, 48}$
   with $f = (16, 77, 110, 48)$, $f(\partial B'_{16, 48}) = (16, 42, 28)$, and
   no interior vertices whose single type-(ii) boundary gluing
   $\{2, 3, 4\} \sim \{3, 4, 15\}$ along $\{3, 4\}$ ($15 \mapsto 2$) produces a
   non-constructible topological and combinatorial $3$-ball $B_{15, 48}$ with
   $f = (15, 75, 109, 48)$, $f(\partial B_{15, 48}) = (15, 39, 26)$, no interior
   vertices, and explicit $84$-step simplicial collapses
   $B_{15, 48} \searrow \partial B_{15, 48} \setminus \{\sigma\}$ for all $26$
   boundary triangles $\sigma$.
2. **Non-abelian $3$-edge-cycle holonomy theorem and Fox $3$-coloring
   obstruction** (`IsConstructibleFaces.toHochster` at `#L154`,
   `IsConstructible.toHochster` at `#L161`, `IsShellableFaces.toHochster` at
   `#L166`, `IsShellable.toHochster` at `#L176`,
   `three_edge_cycle_gauge_cyclic_of_hochsterConstructible` at `#L2956`,
   `counterexampleBall15_fox_obstruction` at `#L7579`,
   `counterexampleBall15_not_hochsterConstructible` at `#L7682`,
   `counterexampleBall15_not_constructible` at `#L7691`, and
   `counterexampleBall15_not_shellable` at `#L7695`): for every group $G$ and
   every Hochster-constructible combinatorial $3$-ball, any flat $G$-connection
   outside a $3$-edge cycle that is gauge-trivial on the punctured boundary is
   globally gauge-cyclic, whereas $B_{15, 48}$ contains a knotted $3$-edge cycle
   $\{0, 1, 2\}$ (boundary edge $\{0, 1\}$ plus $2$-edge interior arc
   $\{0, 2\} \cup \{1, 2\}$) admitting a flat, boundary-trivial $S_3$-connection
   with non-commuting meridian holonomies $(0\;2)$ and $(0\;1)$, ruling out
   Hochster constructibility, constructibility, and shellability simultaneously.
3. **Single-edge gauge-cyclicity under type-(ii) gluings**
   (`single_edge_gauge_cyclic_of_typeIIGluing` at `#L2967` and
   `counterexampleBall15_every_single_edge_gauge_cyclic` at `#L7700`): every
   flat $G$-connection outside any single edge of a type-(ii) gluing of a
   Hochster-constructible combinatorial $3$-ball (in particular, of
   $B_{15, 48}$) is gauge-cyclic, isolating the sharp contrast between unknotted
   $1$-edge interior arcs and knotted $2$-edge interior arcs.
4. **Infinite $3$-ball family for all $n \ge 15$ and complete dimension
   dichotomy** (`constructible_of_simplicialBall_dim_one` at `#L5252`,
   `constructible_of_lc_two_ball_no_interior_vertices` at `#L5734`,
   `exists_nonconstructible_lc_three_ball_of_ge_fifteen` at `#L7735`, and
   `exists_nonconstructible_lc_ball_of_dim_ge_three` at `#L7774`): boundary
   stacking produces non-constructible all-facet locally constructible $3$-balls
   without interior vertices on $n$ vertices and $n + 33$ tetrahedra for every
   $n \ge 15$, iterated simplicial coning produces non-constructible locally
   constructible $d$-balls without interior vertices on $d + 12$ vertices and
   $48$ facets for every $d \ge 3$, while the corresponding implication holds
   for $d = 1$ and $d = 2$ (yielding both shellability and constructibility).

## Repository Layout

- `Mathoverflow516181.lean` -- complete Lean 4 proof (7,805 lines, 1 public
  Mathlib import, 33 public definitions, structures, and inductive predicates,
  30 exported theorems, and 426 private helper declarations; zero `sorry`, zero
  `native_decide`, zero heartbeat overrides, standard axioms `propext`,
  `Classical.choice`, and `Quot.sound` only).
- `Challenge.lean` and `Solution.lean` -- comparator challenge (verbatim public
  definitions and 30 theorem statements) and solution entry point, configured in
  `comparator.json`.
- `paper/mathoverflow_516181.tex` and `paper/mathoverflow_516181.pdf` --
  32-page AMS LaTeX exposition with declaration-to-line index.
- `formalization.yaml` -- project metadata and 30-theorem alignment manifest
  (`v0.4` schema).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, and `docbuild/` --
  Lake package and documentation build configuration (`leanprover/lean4:v4.35.0-rc2`).
- `scripts/`, `test/`, and `.github/workflows/` -- source, metadata, and
  comparator verification tooling.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py Mathoverflow516181.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under
the Apache License 2.0 (see `LICENSE`).

## Registry

Prepared for submission via https://submit.palomar-registry.org/.
