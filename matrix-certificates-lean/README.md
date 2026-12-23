# Lean formalization of "On Matrix Zeros and Matrix Certificates of Polynomial Ideals"

This project is a formalization in [Lean 4](https://lean-lang.org) with
[Mathlib](https://github.com/leanprover-community/mathlib4) of the results of the paper

> Clemens Hofstadler, Peter Krug, Georg Regensburger:
> *On Matrix Zeros and Matrix Certificates of Polynomial Ideals*.

The paper is an extended version of

> Clemens Hofstadler, Peter Krug, Georg Regensburger:
> *Refuting Noncommutative Ideal Membership via Matrix Certificates*.
> Proceedings of ISSAC 2026, pp. 209–218. https://doi.org/10.1145/3815436.3815447

whose results it contains. All numbers of sections, statements, equations and algorithms in this
file and in the Lean files refer to the first paper.

## Summary

* **Scope.** The formalization contains the numbered theorems, lemmas, propositions and
  corollaries of the paper that are due to its authors, that is, all of them except
  Theorems 4, 16 and 43, which the paper quotes from the literature. It also contains the
  definitions and auxiliary lemmas that their statements and proofs need. The tables in
  [Where to find the results](#where-to-find-the-results) list the Lean name of each numbered
  result and of the definitions that their statements use.
* **Checked by Lean.** All proofs are complete and are checked by the kernel of Lean. No
  declaration of the project uses `sorry`, `native_decide` or an axiom other than the three
  standard axioms `propext`, `Classical.choice` and `Quot.sound` of Lean and Mathlib. The
  build checks this for every declaration of the 17 files that contain the formalization
  (`MatrixCertificates/Axioms.lean`).
* **Results of the literature.** Three theorems that the paper quotes are assumed and not
  formalized: Anan'in's theorem, the formula of Eisenbud and Hochster, and Harish-Chandra's
  theorem. They appear as explicit hypotheses of the Lean theorems whose proofs in the paper
  depend on them: Lemma 11, Theorem 12, Theorem 23, Proposition 25 (2), Corollary 26 and
  Theorem 27. In addition, Corollary 26 assumes that the quotient algebra is Noetherian, in
  place of the notion of a `G`-algebra (see
  [Results of the literature that are assumed](#results-of-the-literature-that-are-assumed)).
  Everything else is proved outright.
* **Proofs.** Every numbered result has exactly one proof, and it follows the proof of the
  paper; [Proofs that differ from the paper](#proofs-that-differ-from-the-paper) lists the
  remaining differences.
* A formal proof guarantees that the Lean statement holds. That the Lean statement says what the
  paper says has to be compared by reading. To make this easy, each Lean file begins with a
  description of how its definitions and results relate to the paper, and
  [How the Lean statements relate to the paper](#how-the-lean-statements-relate-to-the-paper)
  lists all known differences.

## Checking the formalization

You need an installation of Lean 4 (see https://lean-lang.org/install/) and about 8 GB of free
disk space. The files `lean-toolchain` and `lake-manifest.json` fix the versions of Lean
(4.33.1) and of Mathlib (tag `v4.33.1`) and its dependencies; they are downloaded automatically.
In the folder of the project, run

```bash
lake exe cache get
```

```bash
lake build
```

The first command downloads Mathlib together with its compiled files, so that Mathlib does not
have to be compiled on your machine. The second command compiles the 19 Lean files of the
project (about 6 300 lines), which takes about two minutes on a laptop. Near the end of its
output it prints

```
info: MatrixCertificates/Axioms.lean:78:0: All 633 declarations of the project depend on no axioms other than propext, Classical.choice and Quot.sound.
```

and its last line is

```
Build completed successfully (8725 jobs).
```

If a proof were incomplete or wrong, or if a declaration depended on another axiom, the build
would fail with an error instead.

Do not run `lake update`: it replaces the fixed versions of Mathlib and its dependencies by the
newest ones, for which the project has not been tested.

To read the statements, open the folder in an editor with Lean support (for example VS Code
with the Lean 4 extension). To see the axioms of a single result, add a line such as
`#print axioms MatrixCertificates.thm_completeness` at the end of
`MatrixCertificates/Axioms.lean`.

## Where to find the results

All files are in the folder `MatrixCertificates/`, and all names are in the namespace
`MatrixCertificates`. The tables list the numbered results of the paper and the definitions that
their Lean statements use; the rows of definitions without a number begin with "definition of".
In the tables, auxiliary lemmas appear only in remarks that help to compare a proof with the
paper. Unless a remark says otherwise, a result is proved without any hypothesis beyond those of
the paper.

### Section 2: Noncommutative Polynomials and Ideal Membership

| Paper | Lean | File | Remarks |
|---|---|---|---|
| Theorem 4 | – | – | quoted from the literature |

### Section 3.1: Matrix Zeros

| Paper | Lean | File | Remarks |
|---|---|---|---|
| Definition 6 | `IsMatrixZero`, `HasMatrixZero`, `ZeroSetSubset` | `Defs.lean` | for `B = R` |
| definition of commuting matrix zeros | `cEval`, `IsCommMatrixZero`, `CommZeroSetSubset` | `Basics.lean` | for `B = K`; `cEval` is the evaluation at commuting matrices |
| Corollary 7 | `weak_matrix_nullstellensatz` | `Commutative.lean` | |
| Corollary 9 | `comm_rabinowitsch` | `Commutative.lean` | |
| Lemma 11 | `uniform_bound` | `Commutative.lean` | assumes `EisenbudHochsterFormula C n` |
| Theorem 12 | `strong_matrix_nullstellensatz` | `Commutative.lean` | assumes `EisenbudHochsterFormula (AlgebraicClosure K) n` |
| Corollary 13 | `hasMatrixZero_of_extension` | `FieldExt.lean` | |

### Section 3.2: Matrix Certificates

| Paper | Lean | File | Remarks |
|---|---|---|---|
| Definition 14 | `IsMatrixCertificate` | `Defs.lean` | for `B = R` |
| Corollary 15 | `matrixCertificate_of_extension` | `FieldExt.lean` | |
| Theorem 16 | – | – | quoted from the literature |
| Definition 17 | `MatrixCertifiable` | `Defs.lean` | |
| Proposition 18 | `prop_decidable` | `Decidable.lean` | computable rings are `IsComputableRing`; in the proof, the two brute-force searches described before the proposition use the tests `Decidability.memTest` and `Decidability.certTest` |
| Proposition 19 | `zeroDim_universal_certificate` | `Certifiable.lean` | |
| Corollary 20 | `matrixCertifiable_of_zeroDim` | `Certifiable.lean` | |
| Definition 21 | `ResiduallyFiniteDim` | `Defs.lean` | |
| Proposition 22 | `prop_characterization` | `Certifiable.lean` | |
| definition of PI-algebras | `IsPI` | `Defs.lean` | |
| Theorem 23 | `thm_pi` | `ModuleFinite.lean` | assumes `AnaninTheorem K` and `EisenbudHochsterFormula (AlgebraicClosure K) n` for all `n` |
| Proposition 25 | `skew_case1`, `skew_case2` | `Skew.lean` | the generators are `skewGens q c`; part (2) has the two hypotheses of Theorem 23 |
| Corollary 26 | `cor_galgebra` | `Certifiable.lean` | has the two hypotheses of Theorem 23 and assumes that the quotient algebra is Noetherian |
| Theorem 27 | `thm_lie_char_zero`, `thm_lie_char_p` | `Lie.lean` | the generators are `lieGens b`; characteristic zero assumes `HarishChandraTheorem K`, characteristic `p` has the two hypotheses of Theorem 23 |

### Section 4.1: Quivers and Matrix Representations

| Paper | Lean | File | Remarks |
|---|---|---|---|
| definition of quivers, paths and compatible polynomials | `XQuiver`, `XQuiver.IsPath`, `XQuiver.compat`, `XQuiver.Compatible` | `Defs.lean`, `MostGeneral.lean` | |
| definition of matrix representations and their realizations | `realize` | `Defs.lean` | a matrix representation is given by dimensions `d` and linear maps `φ` |

### Section 4.2: Q-Matrix Certificates

| Paper | Lean | File | Remarks |
|---|---|---|---|
| definition of matrix zeros on a quiver | `IsMatrixZeroOn` | `Defs.lean` | |
| Definition 31 | `IsQCertificate` | `Defs.lean` | |
| Theorem 32 | `soundness`, `soundness_certificate`, `soundness_proper` | `Soundness.lean` | the main statement and parts (1) and (2); Equation (2) is `polyRep_apply` |
| Corollary 34 | `matrixZeroOn_of_extension`, `qCertificate_of_extension` | `FieldExt.lean` | the two statements; the equations for the matrix entries are those of the ansatz of Section 5.1 (`Ansatz.lean`) |
| Theorem 35 | `thm_finitely_many_paths` | `Paths.lean` | generators without constant terms that are compatible with `Q` are elements of `XQuiver.compat₀`, and `J` is generated by `XQuiver.nonPaths` |

### Section 4.3: Most General Quiver

| Paper | Lean | File | Remarks |
|---|---|---|---|
| Definition 36 | `XQuiver.MoreGeneral`; `XQuiver.Iso`, `XQuiver.quot` | `MostGeneral.lean` | `XQuiver.Iso` and `XQuiver.quot` are the isomorphisms and quotient quivers defined before it |
| Lemma 37 | `lem_mgq` | `MostGeneral.lean` | |
| Definition 38 | `IsMostGeneral`; `XQuiver.NonDegenerate` | `MostGeneral.lean` | `XQuiver.NonDegenerate` is the notion of a non-degenerate quiver defined before it |
| Corollary 39 | `mostGeneral_unique` | `MostGeneral.lean` | |

### Section 5: Computing Matrix Certificates by Ansatz

| Paper | Lean | File | Remarks |
|---|---|---|---|
| definition of the ansatz (Section 5.1) | `AnsatzVar`, `AnsatzEq`, `ansatzEqs`, `repOfPoint` | `Ansatz.lean` | the unknowns, the equations, and the matrix representation given by a point |
| definition of the systems with integer coefficients (Algorithm 3, line 1) | `IsIntegerAnsatzSystem` | `Ansatz.lean` | each equation of the ansatz multiplied by a nonzero integer that clears its denominators; such systems exist (`exists_integerAnsatzSystem`), so Theorem 42 is not vacuous |
| definition of zeros modulo `M`, of lifts and of the affine part (Section 5.2, Algorithm 2) | `IsZeroMod`, `IsLift`; `shift`, `affinePart` | `AlgModel.lean`, `Hensel.lean` | `IsLift` specifies the lifts that Algorithm 2 returns |
| Proposition 41 | `hensel_algorithm_correct` | `Hensel.lean` | the proof for one polynomial is `hensel_step`; Equation (3) is `Hensel.shift_decomp`, in the form `h(a + M y) = h(a) + M q_1(y) + M² T(y)`, where `T` collects the terms of degree at least 2 |
| definition of a successful run of Algorithm 3 | `AlgOutput`; `IsHenselChain`, `IsRatRecon`, `IsRatZero` | `AlgModel.lean` | the algorithm is modelled by a relation between input and output |
| Theorem 42 | `thm_completeness` | `Completeness.lean` | as in the paper, the proof uses Corollary 34, the correspondence of Section 5.1 (`exists_ansatz_zero_of_isQCertificate`, `Ansatz.lean`) and the choice of `p` and `N` (`exists_parameters`, `Hensel.lean`) |

### Section 6: Implementation and Applications

| Paper | Lean | File | Remarks |
|---|---|---|---|
| Theorem 43 | – | – | quoted from the literature |

## Results of the literature that are assumed

The following results are not formalized. The first three are definitions of propositions in
Lean, and the theorems that use them have them as hypotheses. The fourth is a hypothesis of
`cor_galgebra` that takes the place of the notion of a `G`-algebra. None of them is an axiom: a
theorem that does not have them as hypotheses does not depend on them.

| Lean | Statement | Source | Used in |
|---|---|---|---|
| `AnaninTheorem K` (`ModuleFinite.lean`) | Every finitely generated right Noetherian PI-algebra over `K` has an injective `K`-algebra homomorphism into `M_d(L)` for some `d` and some field `L` that is a `K`-algebra. | Anan'in (1992), Theorem (a) | `thm_pi` (Theorem 23) and, through it, `skew_case2` (Proposition 25 (2)), `cor_galgebra` (Corollary 26) and `thm_lie_char_p` (Theorem 27) |
| `HarishChandraTheorem K` (`Lie.lean`) | The universal enveloping algebra of every finite-dimensional Lie algebra over `K` is residually finite-dimensional. | Dixmier (1977), Theorem 2.5.7 (Harish-Chandra), for fields of characteristic zero | `thm_lie_char_zero` (Theorem 27) |
| `EisenbudHochsterFormula C n` (`Commutative.lean`) | For every ideal `I` of `C[x_1,…,x_n]` there is `e ≥ 1` such that `I` contains the intersection of the ideals `I + m^e` over the maximal ideals `m ⊇ I`. | Eisenbud and Hochster (1979), formula (*) | `uniform_bound` (Lemma 11); with `C = AlgebraicClosure K`: `strong_matrix_nullstellensatz` (Theorem 12) and, through it, `thm_pi`, `skew_case2`, `cor_galgebra` and `thm_lie_char_p` |
| hypothesis `hNoeth` of `cor_galgebra` (`Certifiable.lean`) | The quotient algebra is left or right Noetherian. | For `G`-algebras: Levandovskyy (2005), Theorem 4.7 | `cor_galgebra` (Corollary 26) |

The hypotheses pass from one result to the next as in the paper: Theorem 12 is derived from
Lemma 11, the proof of Theorem 23 applies Anan'in's theorem and Theorem 12, Proposition 25 (2)
and Corollary 26 are derived from Theorem 23, and Theorem 27 in characteristic `p` is derived
from Corollary 26. Theorem 12 for polynomials in `n` indeterminates over `K` needs the formula
of Eisenbud and Hochster for `n` indeterminates over the algebraic closure of `K`. Theorem 23
and the results derived from it need the formula for all `n`, since the proof of Theorem 23
applies Theorem 12 to a polynomial ring whose number of indeterminates depends on the embedding
that Anan'in's theorem provides.

Anan'in's theorem gives an embedding into a finite-dimensional algebra over an extension field
`L`; `AnaninTheorem` states the embedding into `M_d(L)` that results from it by the left regular
representation, as in the proof of Theorem 23. `AnaninTheorem.{u, v} K` is the statement for
the algebras that lie in the universe `max u v`, where `u` is the universe of `K`. Theorem 23
and Corollary 26 assume it for the universe `v` of the type `X` of indeterminates;
Proposition 25 (2) and Theorem 27, whose indeterminates are indexed by natural numbers, assume
it for the algebras in the universe of `K` (`AnaninTheorem.{u, 0} K`).

* A. Z. Anan'in: Representability of Noetherian finitely generated algebras. Arch. Math. 59
  (1992), 1–5.
* J. Dixmier: Enveloping Algebras. North-Holland, Amsterdam, 1977.
* D. Eisenbud, M. Hochster: A Nullstellensatz with nilpotents and Zariski's main lemma on
  holomorphic functions. J. Algebra 58 (1979), 157–161.
* V. Levandovskyy: Non-commutative computer algebra for polynomial algebras: Gröbner bases,
  applications and implementation. PhD thesis, Technische Universität Kaiserslautern, 2005.


## How the Lean statements relate to the paper

The description at the beginning of each Lean file explains the formalization of its statements
in detail. The following conventions are used throughout.

* `FreeAlgebra R X` is `R⟨X⟩`. Ideals are two-sided ideals, and `(F)` is `TwoSidedIdeal.span F`.
  The paper fixes finitely many indeterminates and finitely many generators; in Lean, `X` is an
  arbitrary type and `F` an arbitrary set unless a statement assumes `[Finite X]`. So most Lean
  statements are more general than those of the paper. `Quot F` is the quotient `K⟨X⟩/(F)`.
* Definitions 6 and 14 are formalized for matrices over the coefficient ring (`B = R`), which is
  the case used in Definition 17. Matrices over an extension field `C` of `K` are expressed by
  mapping the polynomials to `C⟨X⟩` (`baseChange`).
* Matrix sizes are `d ≥ 1`, as in the paper. `IsMatrixZero`, `IsCommMatrixZero` and
  `IsMatrixCertificate` refer to one size `d` and do not exclude `d = 0`; the theorems state
  `0 < d` where the paper has `d ≥ 1`. `HasMatrixZero`, `ZeroSetSubset`, `CommZeroSetSubset` and
  `MatrixCertifiable` quantify over all sizes `d ≥ 1`. `ResiduallyFiniteDim` does not state
  `d ≥ 1`, which makes no difference: a homomorphism to the zero ring `M_0(K)` maps every
  element to zero.
* Commutative polynomials are `MvPolynomial (Fin n) K`. A commuting matrix zero is a tuple of
  pairwise commuting square matrices at which the polynomials vanish.
* A quiver with edge set `X` is a pair of maps `s t : X → V` (`XQuiver`); the type `V` of
  vertices is arbitrary. A matrix representation consists of dimensions `d : V → ℕ` and linear
  maps `φ x : R^(d (s x)) → R^(d (t x))`. The condition `d v ≥ 1` is part of `IsQCertificate`,
  but not of `IsMatrixZeroOn`; there it is a hypothesis of the theorems (Theorem 32 (2),
  Corollary 34).
* The realization `φ_{v,w}(g)` is `realize Q d φ g v w`. It is defined for every polynomial `g`
  and agrees with the realization of the paper if `g` is compatible with `Q` with source `v` and
  target `w` (`realize_one`, `realize_ι`, `realize_mul`). Generators are given as a family
  `F : ι → R⟨X⟩` together with the pairs of vertices `pos i` at which they are realized. That the
  polynomials are compatible with `Q` is not part of the definitions `IsMatrixZeroOn` and
  `IsQCertificate`; it is a hypothesis of the theorems that need it (Theorem 32), and the other
  results hold without it (Corollary 34, Section 5.1, Theorem 42).

Differences in single statements:

* **Lemma 11.** `EisenbudHochsterFormula C n` states only the nontrivial inclusion of the
  formula, for every ideal of `C[x_1,…,x_n]`. Like the paper, `uniform_bound` asserts only that
  a bound `D` exists. The proof takes the dimension of `C[x_1,…,x_n]/(x_1,…,x_n)^e` for `D`,
  which is the number of monomials of degree less than `e` that the paper takes.
* **Proposition 18.** The paper does not define computable rings. In Lean, a computable ring is
  a commutative ring whose elements are coded by natural numbers such that addition,
  multiplication and negation are computable in the sense of Mathlib (`IsComputableRing`).
  Polynomials are given by codes (lists of pairs of a coefficient and a word), "decidable" is
  Mathlib's `ComputablePred` and "semi-decidable" is `REPred`. The generators are fixed and the
  input is the polynomial `f`. The file `Decidable.lean` explains these notions.
* **Theorem 23** is stated with a set `F` of generators that may be infinite.
* **Corollary 26** is stated for every set `F` of generators such that `K⟨X⟩/(F)` is a left or
  right Noetherian PI-algebra, not only for generators of the form of Equation (1).
* **Theorem 27** is formalized as two theorems, one for characteristic zero and one for
  characteristic `p`. Lean indexes the indeterminates by `0, …, m - 1`. The Lie algebra lies in
  the same universe as `K`.
* **Theorem 32 (2)** has a vertex `v` as an argument, that is, it assumes that the quiver has a
  vertex.
* **Theorem 35** allows infinitely many generators, indeterminates and vertices. If there are no
  vertices, it holds trivially, but the identity `T_1 = J` in the proof of the paper does not;
  the Lean proof treats this case separately.
* **Definition 38.** The quivers `Q'` in condition 2 have their vertices in the same universe as
  those of `Q`.
* **Corollary 39** assumes that the two quivers have their vertices in the same universe.
* **Proposition 41** is proved for an arbitrary modulus `M` in place of `p^M`. The Lean statement
  says that the lifts of `a` are exactly the points `a + M b`, where `b` solves the linear system
  of Algorithm 2.
* **Rational reconstruction.** The paper refers to the literature for it. The Lean definition
  `IsRatRecon` uses the bounds `2 · num² < m` and `2 · den² ≤ m` for the modulus `m`.
* **Theorem 42** is a statement about the model of Algorithm 3. There are parameters `(D, p, N)`
  such that, for every system that line 1 may compute (each equation of the ansatz multiplied by
  a nonzero integer that clears its denominators, `IsIntegerAnsatzSystem`), lines 2 to 9 have a
  successful run (`AlgOutput`), so that the algorithm does not return `⊥`, and line 8 translates
  the point of every successful run into a `Q`-matrix certificate over `ℚ` with the dimensions
  `D` (`repOfPoint`). `X` is finite. That the polynomials are compatible with `Q` is not
  needed.

## Proofs that differ from the paper

Every numbered result has exactly one proof in this project, and the proofs follow the proofs of
the paper. The following differences remain.

* **Theorem 12.** As in the paper, the proof applies Lemma 11 over the algebraic closure `K̄` of
  `K` and then represents the entries of the matrices by matrices over `K`. It adds a step that
  the paper leaves implicit: if `h ∉ (H)` in `K[x]`, then the image of `h` does not lie in the
  ideal generated by the images of `H` in `K̄[x]` (`Commutative.mem_span_of_map_mem_span`). For
  the finite extension of `K` that contains the entries, it takes the `K`-subalgebra of `K̄`
  generated by the entries.
* **Proposition 18.** "Running both searches in parallel" is Post's theorem: a predicate is
  decidable if it and its complement are semi-decidable.
* **The discussion after Theorem 23**, which the proofs of Proposition 25 (2) and of Theorem 27
  use, is proved as two auxiliary lemmas with the arguments of the paper
  (`IsModuleFiniteOverCentral.isNoetherianRing`, `IsModuleFiniteOverCentral.isPI`). Instead of
  the central subalgebra `C`, the Lean proofs use a polynomial ring that maps onto `C`. Of "left
  and right Noetherian", only "left" is proved, which is what Theorem 23 needs. The proof that
  the algebra is a PI-algebra also shows that the polynomial `p` is not zero.
* **Corollary 26.** The first step of the paper, that the larger ideal is finitely generated, is
  not needed, since `thm_pi` allows arbitrary sets of generators.
* **Theorem 27 in characteristic `p`.** The proof has the steps of the paper: `B = K⟨X⟩/I` is a
  finitely generated module over a finitely generated central subalgebra, hence a PI-algebra,
  and Corollary 26 gives the claim. The first step is proved in `B` itself, without the
  isomorphism `B ≅ U(g)` and without the theorem of Strade and Farnsteiner. Where the paper
  uses that `U(g)` is a `G`-algebra, the Lean proof uses that `B` is left Noetherian by the
  discussion after Theorem 23, since `cor_galgebra` assumes the Noetherian property in place of
  the notion of a `G`-algebra.
* **Theorem 35.** The two sentences "the sum of the terms of `g ∈ I` with exactly `k` breaks
  lies in `I`; hence a polynomial in `I + T_N` whose monomials have fewer than `N` breaks lies
  in `I`" are proved in one step, with the map that deletes all monomials with at least `N`
  breaks (`Paths.trunc_mem`, `Paths.mem_span_of_lt`). A quiver without vertices is treated
  separately, see the differences in single statements above.

## Files

| File | Contents |
|---|---|
| `Defs.lean` | definitions of Sections 3 and 4: matrix zeros, matrix certificates, quivers, `Q`-matrix certificates |
| `Basics.lean` | monomials, quotients, extension of the coefficients, commuting matrices |
| `Quiver.lean` | Section 4.1: realizations of compatible polynomials |
| `Soundness.lean` | Theorem 32 |
| `Commutative.lean` | Section 3.1: Corollaries 7 and 9, Lemma 11, Theorem 12 |
| `FieldExt.lean` | Corollaries 13, 15 and 34 |
| `Decidable.lean` | Proposition 18 |
| `Certifiable.lean` | Propositions 19 and 22, Corollaries 20 and 26 |
| `ModuleFinite.lean` | Theorem 23; the discussion after it on algebras that are finitely generated modules over a central subalgebra |
| `Skew.lean` | Proposition 25; homogeneous ideals |
| `Lie.lean` | Theorem 27 |
| `Paths.lean` | Theorem 35 |
| `MostGeneral.lean` | Section 4.3: Definitions 36 and 38, Lemma 37, Corollary 39 |
| `AlgModel.lean` | the model of Algorithms 2 and 3 |
| `Ansatz.lean` | Section 5.1; the systems with integer coefficients of Section 5.2 |
| `Hensel.lean` | Proposition 41, rational reconstruction, completeness of the search for one system |
| `Completeness.lean` | Theorem 42 |
| `Axioms.lean` | the check of the axioms |

`MatrixCertificates.lean` imports all of them.

## Use of AI

The Lean code was written with the AI models Claude Opus 5.5 and Claude Fable 5.2 (Anthropic),
as stated in the declaration on the use of AI in the paper. All proofs are checked by the kernel
of Lean, so their correctness does not depend on how they were found.
