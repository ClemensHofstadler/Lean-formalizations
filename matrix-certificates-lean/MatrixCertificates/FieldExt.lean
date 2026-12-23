import MatrixCertificates.Commutative
import MatrixCertificates.Ansatz

/-!
# Matrix zeros and certificates over extension fields (Corollaries 13, 15 and 34 of the paper)

If noncommutative polynomials over a field `K` have a matrix zero, a matrix certificate of
non-membership, a matrix zero on a quiver `Q`, or a `Q`-matrix certificate over an extension
field `C ⊇ K`, then they have one over `K` itself. This file proves these statements
(Corollaries 13, 15 and 34). The proof of Theorem 42 (`Completeness.lean`) uses Corollary 34.

## Main results
* `hasMatrixZero_of_extension`: Corollary 13. Proved, following the paper.
* `matrixCertificate_of_extension`: Corollary 15. Proved, following the paper.
* `matrixZeroOn_of_extension`: Corollary 34, first statement (matrix zeros on `Q`). Proved,
  following the paper.
* `qCertificate_of_extension`: Corollary 34, second statement (`Q`-matrix certificates).
  Proved, following the paper.

## Auxiliary lemmas
The namespace `MatrixCertificates.FieldExt` contains the steps of these proofs:
* `FieldExt.exists_algHom_of_zero`: a set of commutative polynomials in finitely many
  indeterminates with a common zero in `C` generates a proper ideal, so the weak commutative
  matrix Nullstellensatz (Corollary 7, `weak_matrix_nullstellensatz`) gives a `K`-algebra
  homomorphism `ρ : K[σ] → M_e(K)`, `e ≥ 1`, that kills the set.
* `FieldExt.mapMatrix_aeval_lift`: evaluating `g(Y)` for matrices `Y` over `K[σ]` at a point.
* `FieldExt.map_prod_rabinowitsch`: a homomorphism `ρ : K[σ] → M_e(K)` that kills all entries
  of a matrix `M` maps the product `∏_{i,j} (1 - t_{i,j} M_{i,j})` to the identity matrix.
* The entrywise application `FieldExt.blk` of `ρ : S → M_e(K)` to matrices over a commutative
  `K`-algebra `S` (the "higher-dimensional matrices" of the paper) and its compatibility with
  sums, products, scalars and evaluation (`FieldExt.blk_add`, `FieldExt.blk_mul`,
  `FieldExt.blk_smul`, `FieldExt.evalMat_blk` and others).
* Words that label no path are realized by zero (`FieldExt.blockRep_monomial_single_of_not_path`,
  `FieldExt.realize_monomial_of_not_path`); the realizations for the block matrices over `K` are
  `ρ` applied entrywise to the realizations over `S` (`FieldExt.transfer_path`,
  `FieldExt.transfer`).

## Notes on the formalization
* As in the paper, `C` is an arbitrary extension field of `K`, given as a field `C` with
  `[Algebra K C]`; it may live in any universe. The set `X` of variables is finite. Matrix sizes
  are `d ≥ 1` (`0 < d`), and the matrix representations of `Q` have dimensions `d p ≥ 1` at
  every vertex `p`, as in the paper.
* The generators are an arbitrary set `F` (Corollaries 13 and 15) or an arbitrary family `F`
  indexed by `ι`, with the pair of vertices `pos i` at which `F i` is realized (Corollary 34);
  they need not be finite. The entry equations then generate an ideal of a polynomial ring in
  finitely many indeterminates, and Corollary 7 is stated for arbitrary sets of polynomials.
* Corollary 34: the compatibility hypotheses of the paper are not needed and are omitted. The
  realization `realize Q d φ g v w` of `Defs.lean` is defined for every polynomial `g`; for `g`
  compatible with `Q` with source `v` and target `w` it is the realization `φ_{v,w}(g)` of the
  paper.
* The proofs follow the argument of the paper. Corollary 13: for the size `d` of the given zero
  over `C`, the generic matrices `Y x = (y_{x,i,j})` over `K[y]` (`y` indexed by
  `X × Fin d × Fin d`); the entries of the `A x` are a common zero in `C` of the entries of the
  `g(Y)`, `g ∈ F`; Corollary 7 gives `ρ : K[y] → M_e(K)` that kills them, and the block
  matrices `(ρ(y_{x,i,j}))_{i,j}` of size `d e` are a matrix zero over `K`. Corollary 15: in
  addition one unknown `t_{i,j}` for every entry of `f(Y)` and the product
  `∏_{i,j} (1 - t_{i,j} f(Y)_{i,j})` of the Rabinowitsch equations, solved in `C` by
  `t_{i₀,j₀} = 1 / f(A)_{i₀,j₀}` at a nonzero entry and `t = 0` elsewhere; if `ρ` killed all
  entries of `f(Y)`, it would map the product to the identity matrix, which is not zero since
  `e ≥ 1`. Corollary 34: the same with the symbolic matrices and the equations of the ansatz of
  Section 5.1 (`genericRep`, `ansatzEqs` in `Ansatz.lean`); the certificate over `C` gives a
  zero in `C` of the equations (`exists_ansatzEqs_zero_of_isQCertificate` over `C` together with
  `Ansatz.aeval_realizeMat`). The first statement uses only the entry equations; if `V` is empty
  it is trivial.
* Corollary 7 is stated for indeterminates indexed by `Fin n`; `FieldExt.exists_algHom_of_zero`
  renames the finitely many indeterminates accordingly.
-/

namespace MatrixCertificates

open FreeAlgebra

universe u v w

namespace FieldExt

section Nullstellensatz

variable {K : Type u} [Field K]

/-- Step of the proofs of Corollaries 13, 15 and 34: if a set `H` of commutative polynomials in
finitely many indeterminates `σ` has a common zero `b` in a field `C ⊇ K`, then the ideal it
generates is proper, and the weak commutative matrix Nullstellensatz (Corollary 7) gives
commuting matrices over `K` of a size `e ≥ 1` on which all `h ∈ H` vanish, in the form of a
`K`-algebra homomorphism `ρ : K[σ] → M_e(K)` that kills `H`. -/
theorem exists_algHom_of_zero {σ : Type*} [Finite σ] {C : Type*} [Field C] [Algebra K C]
    (H : Set (MvPolynomial σ K)) (b : σ → C) (hb : ∀ g ∈ H, MvPolynomial.aeval b g = 0) :
    ∃ e, 0 < e ∧ ∃ ρ : MvPolynomial σ K →ₐ[K] Matrix (Fin e) (Fin e) K, ∀ g ∈ H, ρ g = 0 := by
  -- `H` lies in the kernel of the evaluation at `b`, so the ideal it generates is proper
  have hH : Ideal.span H ≠ ⊤ := by
    intro htop
    apply RingHom.ker_ne_top (MvPolynomial.aeval b : MvPolynomial σ K →ₐ[K] C)
    rw [eq_top_iff, ← htop, Ideal.span_le]
    exact hb
  -- the indeterminates are renamed to `Fin n`, as in Corollary 7
  let R := MvPolynomial.renameEquiv K (Finite.equivFin σ)
  have hH' : Ideal.span (R '' H) ≠ ⊤ := by
    intro htop
    apply hH
    have h := congrArg (Ideal.map R.symm) htop
    rwa [Ideal.map_span, Ideal.map_top, Set.image_image, Set.image_congr' fun g =>
      R.symm_apply_apply g, Set.image_id'] at h
  obtain ⟨e, A, he, ⟨hA, hz⟩, -⟩ := weak_matrix_nullstellensatz (R '' H) hH'
  exact ⟨e, he, (cEval A hA).comp R.toAlgHom, fun g hg => hz _ ⟨g, hg, rfl⟩⟩

/-- Step of the proofs of Corollaries 13 and 15: evaluating the entries of `g(Y)`, for matrices
`Y x` over `K[σ]`, at a point `b` gives `g` evaluated at the matrices `Y x` evaluated at `b`. -/
theorem mapMatrix_aeval_lift {σ X : Type*} {d : ℕ} {C : Type*} [CommRing C] [Algebra K C]
    (Y : X → Matrix (Fin d) (Fin d) (MvPolynomial σ K)) (b : σ → C) (g : FreeAlgebra K X) :
    (MvPolynomial.aeval b).mapMatrix (FreeAlgebra.lift K Y g) =
      FreeAlgebra.lift K (fun x => (MvPolynomial.aeval b).mapMatrix (Y x)) g := by
  have h : (MvPolynomial.aeval b).mapMatrix.comp (FreeAlgebra.lift K Y) =
      FreeAlgebra.lift K (fun x => (MvPolynomial.aeval b).mapMatrix (Y x)) := by
    apply FreeAlgebra.hom_ext
    funext x
    simp
  exact DFunLike.congr_fun h g

/-- Step of the proofs of Corollaries 15 and 34: a `K`-algebra homomorphism `ρ : K[σ] → M_e(K)`
that kills all entries of a matrix `M` maps the product `∏_{i,j} (1 - t_{i,j} M_{i,j})` of the
Rabinowitsch equations to the identity matrix. -/
theorem map_prod_rabinowitsch {σ : Type*} {e m n : ℕ}
    (ρ : MvPolynomial σ K →ₐ[K] Matrix (Fin e) (Fin e) K) (t : Fin m → Fin n → σ)
    (M : Matrix (Fin m) (Fin n) (MvPolynomial σ K)) (h : ∀ i j, ρ (M i j) = 0) :
    ρ (∏ i, ∏ j, (1 - MvPolynomial.X (t i j) * M i j)) = 1 := by
  have hmul : ∀ a c, ρ a = 1 → ρ c = 1 → ρ (a * c) = 1 := fun a c ha hc => by
    rw [map_mul, ha, hc, one_mul]
  refine Finset.prod_induction _ (fun a => ρ a = 1) hmul (map_one ρ) fun i _ =>
    Finset.prod_induction _ (fun a => ρ a = 1) hmul (map_one ρ) fun j _ => ?_
  rw [map_sub, map_one, map_mul, h, mul_zero, sub_zero]

end Nullstellensatz

section Blk

variable {K : Type u} [Field K] {S : Type*} [CommRing S] [Algebra K S]

/-- Entrywise application of `ρ : S → M_e(K)` to an `n × m` matrix over `S`, as an
`(n e) × (m e)` block matrix over `K`. -/
noncomputable def blk {e : ℕ} (ρ : S →ₐ[K] Matrix (Fin e) (Fin e) K) {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) S) : Matrix (Fin (n * e)) (Fin (m * e)) K :=
  Matrix.of fun I J => ρ (M (finProdFinEquiv.symm I).1 (finProdFinEquiv.symm J).1)
    (finProdFinEquiv.symm I).2 (finProdFinEquiv.symm J).2

variable {e : ℕ} (ρ : S →ₐ[K] Matrix (Fin e) (Fin e) K)

theorem blk_apply {m n : ℕ} (M : Matrix (Fin n) (Fin m) S) (i : Fin n) (a : Fin e) (j : Fin m)
    (b : Fin e) : blk ρ M (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = ρ (M i j) a b := by
  simp only [blk, Matrix.of_apply, Equiv.symm_apply_apply]

theorem blk_mul {l m n : ℕ} (M : Matrix (Fin n) (Fin m) S) (N : Matrix (Fin m) (Fin l) S) :
    blk ρ (M * N) = blk ρ M * blk ρ N := by
  ext I J
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective I
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective J
  rw [blk_apply, Matrix.mul_apply, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type, map_sum]
  simp only [Matrix.sum_apply, map_mul, Matrix.mul_apply, blk_apply]

theorem blk_one {n : ℕ} : blk ρ (1 : Matrix (Fin n) (Fin n) S) = 1 := by
  ext I J
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective I
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective J
  simp only [blk_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h : i = j
  · subst h
    simp [Matrix.one_apply]
  · simp [h]

theorem blk_zero {m n : ℕ} : blk ρ (0 : Matrix (Fin n) (Fin m) S) = 0 := by
  ext I J
  simp [blk]

theorem blk_add {m n : ℕ} (M N : Matrix (Fin n) (Fin m) S) :
    blk ρ (M + N) = blk ρ M + blk ρ N := by
  ext I J
  simp [blk]

theorem blk_smul {m n : ℕ} (c : K) (M : Matrix (Fin n) (Fin m) S) :
    blk ρ (c • M) = c • blk ρ M := by
  ext I J
  simp [blk]

theorem blk_eq_zero {m n : ℕ} {M : Matrix (Fin n) (Fin m) S} (h : ∀ i j, ρ (M i j) = 0) :
    blk ρ M = 0 := by
  ext I J
  simp [blk, h]

theorem blk_ne_zero {m n : ℕ} {M : Matrix (Fin n) (Fin m) S} {i : Fin n} {j : Fin m}
    (h : ρ (M i j) ≠ 0) : blk ρ M ≠ 0 := by
  intro h0
  apply h
  ext a b
  rw [← blk_apply, h0]
  rfl

/-- Evaluating `g` at the block matrices `blk ρ (Y x)` is applying `blk ρ` to `g(Y)`. -/
theorem evalMat_blk {X : Type*} {d : ℕ} (Y : X → Matrix (Fin d) (Fin d) S)
    (g : FreeAlgebra K X) :
    evalMat (fun x => blk ρ (Y x)) g = blk ρ (FreeAlgebra.lift K Y g) := by
  induction g using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, blk_smul, blk_one]
  | grade1 x => simp [evalMat]
  | mul a c ha hc => rw [map_mul, map_mul, ha, hc, blk_mul]
  | add a c ha hc => rw [map_add, map_add, ha, hc, blk_add]

end Blk

section Paths

variable {R : Type*} [CommRing R] {X : Type v} {V : Type w} [DecidableEq V] (Q : XQuiver X V)
  (d : V → ℕ) (φ : ∀ x, Vec R (d (Q.s x)) →ₗ[R] Vec R (d (Q.t x)))

/-- A word that labels no path starting at `v` kills the `v`-component. -/
theorem blockRep_monomial_single_of_not_path (l : List X) (v : V) (m : Vec R (d v))
    (h : ¬ ∃ q, Q.IsPath l v q) : blockRep Q d φ (monomial R l) (Pi.single v m) = 0 := by
  induction l with
  | nil => exact absurd ⟨v, rfl⟩ h
  | cons x l ih =>
    rw [monomial_cons, map_mul, Module.End.mul_apply]
    by_cases hq : ∃ q, Q.IsPath l v q
    · obtain ⟨q, hq⟩ := hq
      rw [blockRep_single Q d φ (mem_compat_of_isPath hq), blockRep_ι]
      have hne : q ≠ Q.s x := fun h' => h ⟨Q.t x, h' ▸ hq, rfl⟩
      simp [Pi.single_eq_of_ne' hne]
    · rw [ih hq, map_zero]

/-- The realization of a word that labels no path from `v` to `w` is zero. -/
theorem realize_monomial_of_not_path (l : List X) (v w : V) (h : ¬ Q.IsPath l v w) :
    realize Q d φ (monomial R l) v w = 0 := by
  apply LinearMap.ext
  intro m
  rw [realize_apply, LinearMap.zero_apply]
  by_cases hq : ∃ q, Q.IsPath l v q
  · obtain ⟨q, hq⟩ := hq
    rw [blockRep_single Q d φ (mem_compat_of_isPath hq)]
    have hne : w ≠ q := fun h' => h (h' ▸ hq)
    exact Pi.single_eq_of_ne hne _
  · rw [blockRep_monomial_single_of_not_path Q d φ l v m hq]
    rfl

end Paths

section Transfer

variable {K : Type u} [Field K] {S : Type*} [CommRing S] [Algebra K S] {X : Type v}
  {V : Type w} [DecidableEq V] (Q : XQuiver X V) (d : V → ℕ)
  (φ : ∀ x, Vec S (d (Q.s x)) →ₗ[S] Vec S (d (Q.t x))) {e : ℕ}
  (ρ : S →ₐ[K] Matrix (Fin e) (Fin e) K)

/-- Transfer for path monomials. -/
theorem transfer_path (l : List X) (v w : V) (hl : Q.IsPath l v w) :
    realize Q (fun p => d p * e) (fun x => Matrix.toLin' (blk ρ (LinearMap.toMatrix' (φ x))))
        (monomial K l) v w =
      Matrix.toLin' (blk ρ (realizeMat Q d φ (monomial S l) v w)) := by
  induction l generalizing w with
  | nil =>
    have h : v = w := hl
    subst h
    rw [monomial_nil, monomial_nil, realize_one, realizeMat, realize_one, LinearMap.toMatrix'_id,
      blk_one, Matrix.toLin'_one]
  | cons x l ih =>
    obtain ⟨hl, rfl⟩ := hl
    simp only [realizeMat] at ih ⊢
    rw [monomial_cons, monomial_cons, realize_mul _ _ _ (mem_compat_of_isPath hl), realize_ι,
      ih (Q.s x) hl, realize_mul Q d φ (mem_compat_of_isPath hl), realize_ι,
      LinearMap.toMatrix'_comp, blk_mul, Matrix.toLin'_mul]

/-- The realization of `g` for the block matrices obtained by applying `ρ` entrywise to the
matrices of the `φ x` is `ρ` applied entrywise to the matrix of the realization of the base
change of `g` for the `φ x`. -/
theorem transfer (g : FreeAlgebra K X) (v w : V) :
    realize Q (fun p => d p * e) (fun x => Matrix.toLin' (blk ρ (LinearMap.toMatrix' (φ x)))) g
        v w =
      Matrix.toLin' (blk ρ (realizeMat Q d φ (baseChange g) v w)) := by
  have hg : g ∈ Submodule.span K (Set.range (monomial K : List X → FreeAlgebra K X)) := by
    rw [span_range_monomial]; trivial
  induction hg using Submodule.span_induction generalizing v w with
  | mem g hg =>
    obtain ⟨l, rfl⟩ := hg
    rw [baseChange_monomial]
    by_cases hl : Q.IsPath l v w
    · exact transfer_path Q d φ ρ l v w hl
    · rw [realize_monomial_of_not_path _ _ _ l v w hl, realizeMat,
        realize_monomial_of_not_path Q d φ l v w hl, map_zero, blk_zero, map_zero]
  | zero =>
    rw [realize_zero, map_zero, realizeMat, realize_zero, map_zero, blk_zero, map_zero]
  | add a b _ _ ha hb =>
    simp only [realizeMat] at ha hb ⊢
    rw [realize_add, ha, hb, map_add, realize_add, map_add, blk_add, map_add]
  | smul c a _ ha =>
    simp only [realizeMat] at ha ⊢
    rw [realize_smul, ha, map_smul, ← algebraMap_smul S c (baseChange a), realize_smul, map_smul,
      algebraMap_smul, blk_smul, map_smul]

end Transfer

end FieldExt

open FieldExt

/-- **Corollary 13**: if `F` has a matrix zero over an extension field `C` of `K`, it has one
over `K`. As in the paper, by the weak commutative matrix Nullstellensatz (Corollary 7) for the
entry equations of the generic matrices, and block matrices. -/
theorem hasMatrixZero_of_extension {K : Type u} [Field K] {C : Type*} [Field C] [Algebra K C]
    {X : Type v} [Finite X] (F : Set (FreeAlgebra K X))
    (h : HasMatrixZero (baseChange '' F : Set (FreeAlgebra C X))) : HasMatrixZero F := by
  obtain ⟨d, hd, A, hA⟩ := h
  -- the generic matrices `Y x = (y_{x,i,j})` over `K[y]`
  let Y : X → Matrix (Fin d) (Fin d) (MvPolynomial (X × Fin d × Fin d) K) :=
    fun x => Matrix.of fun i j => MvPolynomial.X (x, i, j)
  -- the entries of the `A x` are a common zero in `C` of the entries of the `g(Y)`, `g ∈ F`
  let b : X × Fin d × Fin d → C := fun p => A p.1 p.2.1 p.2.2
  have hb : ∀ g, (MvPolynomial.aeval b).mapMatrix (FreeAlgebra.lift K Y g) =
      evalMat A (baseChange g) := by
    intro g
    have hY : (fun x => (MvPolynomial.aeval b).mapMatrix (Y x)) = A := by
      funext x
      ext i j
      simp [Y, b]
    rw [mapMatrix_aeval_lift, hY, evalMat_baseChange]
  obtain ⟨e, he, ρ, hρ⟩ := exists_algHom_of_zero
    {p | ∃ g ∈ F, ∃ i j, p = FreeAlgebra.lift K Y g i j} b (by
      rintro _ ⟨g, hg, i, j, rfl⟩
      have := congrFun (congrFun (hb g) i) j
      rw [hA _ ⟨g, hg, rfl⟩] at this
      exact this)
  -- the block matrices `(ρ(y_{x,i,j}))_{i,j}` of size `d e` are a matrix zero over `K`
  refine ⟨d * e, Nat.mul_pos hd he, fun x => blk ρ (Y x), fun g hg => ?_⟩
  rw [evalMat_blk]
  exact blk_eq_zero ρ fun i j => hρ _ ⟨g, hg, i, j, rfl⟩

/-- **Corollary 15**: a matrix certificate of non-membership over an extension field `C` of `K`
yields one over the coefficient field `K`. As in the paper, by the weak commutative matrix
Nullstellensatz (Corollary 7) for the entry equations of the generic matrices together with the
product of the Rabinowitsch equations for the entries of `f`, and block matrices. -/
theorem matrixCertificate_of_extension {K : Type u} [Field K] {C : Type*} [Field C]
    [Algebra K C] {X : Type v} [Finite X] (F : Set (FreeAlgebra K X)) (f : FreeAlgebra K X)
    (h : ∃ d : ℕ, 0 < d ∧ ∃ A : X → Matrix (Fin d) (Fin d) C,
      IsMatrixCertificate (baseChange '' F : Set (FreeAlgebra C X)) (baseChange f) A) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : X → Matrix (Fin d) (Fin d) K, IsMatrixCertificate F f A := by
  classical
  obtain ⟨d, hd, A, hA, hne⟩ := h
  -- the generic matrices `Y x = (y_{x,i,j})` over `K[y, t]`
  let Y : X → Matrix (Fin d) (Fin d) (MvPolynomial ((X × Fin d × Fin d) ⊕ (Fin d × Fin d)) K) :=
    fun x => Matrix.of fun i j => MvPolynomial.X (Sum.inl (x, i, j))
  -- the product of the Rabinowitsch equations `1 - t_{i,j} f(Y)_{i,j}`
  let P := ∏ i, ∏ j, (1 - MvPolynomial.X (Sum.inr (i, j)) * FreeAlgebra.lift K Y f i j)
  -- a nonzero entry of `f(A)`
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, evalMat A (baseChange f) i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (Matrix.ext hc)
  -- the entries of the `A x`, and `t_{i₀,j₀} = 1 / f(A)_{i₀,j₀}`, `t = 0` elsewhere, are a common
  -- zero in `C` of the entries of the `g(Y)`, `g ∈ F`, and of `P`
  let b : (X × Fin d × Fin d) ⊕ (Fin d × Fin d) → C :=
    Sum.elim (fun p => A p.1 p.2.1 p.2.2)
      (fun q => if q = (i₀, j₀) then (evalMat A (baseChange f) i₀ j₀)⁻¹ else 0)
  have hb : ∀ g, (MvPolynomial.aeval b).mapMatrix (FreeAlgebra.lift K Y g) =
      evalMat A (baseChange g) := by
    intro g
    have hY : (fun x => (MvPolynomial.aeval b).mapMatrix (Y x)) = A := by
      funext x
      ext i j
      simp [Y, b]
    rw [mapMatrix_aeval_lift, hY, evalMat_baseChange]
  obtain ⟨e, he, ρ, hρ⟩ := exists_algHom_of_zero
    (insert P {p | ∃ g ∈ F, ∃ i j, p = FreeAlgebra.lift K Y g i j}) b (by
      rintro _ (rfl | ⟨g, hg, i, j, rfl⟩)
      · have hf : ∀ i j, MvPolynomial.aeval b (FreeAlgebra.lift K Y f i j) =
            evalMat A (baseChange f) i j := fun i j => congrFun (congrFun (hb f) i) j
        simp only [P, map_prod, map_sub, map_one, map_mul, MvPolynomial.aeval_X, hf]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀)
          (Finset.prod_eq_zero (Finset.mem_univ j₀) ?_)
        simp [b, hij]
      · have := congrFun (congrFun (hb g) i) j
        rw [hA _ ⟨g, hg, rfl⟩] at this
        exact this)
  have : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
  refine ⟨d * e, Nat.mul_pos hd he, fun x => blk ρ (Y x),
    fun g hg => ?_, ?_⟩
  · -- the block matrices are a matrix zero of `F`
    rw [evalMat_blk]
    exact blk_eq_zero ρ fun i j => hρ _ (Or.inr ⟨g, hg, i, j, rfl⟩)
  · -- `ρ` does not kill all entries of `f(Y)`, otherwise it would map `P` to `1`
    rw [evalMat_blk]
    obtain ⟨i, j, hρf⟩ : ∃ i j, ρ (FreeAlgebra.lift K Y f i j) ≠ 0 := by
      by_contra hc
      push Not at hc
      apply one_ne_zero (α := Matrix (Fin e) (Fin e) K)
      rw [← hρ P (Set.mem_insert _ _)]
      exact (map_prod_rabinowitsch ρ (fun i j => Sum.inr (i, j)) _ hc).symm
    exact blk_ne_zero ρ hρf

/-- **Corollary 34**, first statement: a matrix zero on `Q` (of dimensions `d p ≥ 1`) over an
extension field `C` of `K` yields one over `K`. The compatibility hypothesis is not needed. As
for Corollary 13: Corollary 7 for the entry equations of the ansatz of Section 5.1, and block
matrices. -/
theorem matrixZeroOn_of_extension {K : Type u} [Field K] {C : Type*} [Field C] [Algebra K C]
    {X : Type v} [Finite X] {V : Type w} [DecidableEq V] (Q : XQuiver X V) {ι : Type*}
    (F : ι → FreeAlgebra K X) (pos : ι → V × V)
    (h : ∃ (d : V → ℕ) (φ : ∀ x, Vec C (d (Q.s x)) →ₗ[C] Vec C (d (Q.t x))),
      (∀ p, 0 < d p) ∧ IsMatrixZeroOn Q d φ (fun i => (baseChange (F i) : FreeAlgebra C X)) pos) :
    ∃ (d : V → ℕ) (φ : ∀ x, Vec K (d (Q.s x)) →ₗ[K] Vec K (d (Q.t x))),
      (∀ p, 0 < d p) ∧ IsMatrixZeroOn Q d φ F pos := by
  obtain ⟨d, φ, hd, hzero⟩ := h
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · exact ⟨d, fun x => isEmptyElim (Q.s x), hd, fun i => isEmptyElim (pos i).1⟩
  -- the entries of the `φ x` as a point in `C` (the unknowns `t` of the ansatz are not used)
  let b : AnsatzVar Q d v v → C := Sum.elim (fun p => LinearMap.toMatrix' (φ p.1) p.2.1 p.2.2) 0
  have hrep : repOfPoint Q d v v b = φ := by
    funext x
    change Matrix.mulVecLin (LinearMap.toMatrix' (φ x)) = φ x
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  -- it is a common zero of the entries of the symbolic matrices `φ(F i)`
  obtain ⟨e, he, ρ, hρ⟩ := exists_algHom_of_zero
    (Set.range fun k : Σ i, Fin (d (pos i).2) × Fin (d (pos i).1) =>
      realizeMat Q d (genericRep Q d K v v) (baseChange (F k.1)) (pos k.1).1 (pos k.1).2
        k.2.1 k.2.2) b (by
      rintro _ ⟨⟨i, j, k⟩, rfl⟩
      rw [Ansatz.aeval_realizeMat, hrep, realizeMat, hzero i, map_zero]
      rfl)
  -- the block matrices are a matrix zero on `Q` over `K`
  refine ⟨fun p => d p * e,
    fun x => Matrix.toLin' (blk ρ (LinearMap.toMatrix' (genericRep Q d K v v x))),
    fun p => Nat.mul_pos (hd p) he, fun i => ?_⟩
  rw [transfer, blk_eq_zero ρ fun j k => hρ _ ⟨⟨i, j, k⟩, rfl⟩, map_zero]

/-- **Corollary 34**, second statement: a `Q`-matrix certificate over an extension field `C`
of `K` yields one over `K`. The compatibility hypotheses are not needed. As for Corollary 15:
the certificate over `C` gives a zero in `C` of the equations of the ansatz of Section 5.1;
Corollary 7 and block matrices. -/
theorem qCertificate_of_extension {K : Type u} [Field K] {C : Type*} [Field C] [Algebra K C]
    {X : Type v} [Finite X] {V : Type w} [DecidableEq V] (Q : XQuiver X V) {ι : Type*}
    (F : ι → FreeAlgebra K X) (pos : ι → V × V) (f : FreeAlgebra K X) (v w : V)
    (h : ∃ (d : V → ℕ) (φ : ∀ x, Vec C (d (Q.s x)) →ₗ[C] Vec C (d (Q.t x))),
      IsQCertificate Q d φ (fun i => (baseChange (F i) : FreeAlgebra C X)) pos
        (baseChange f) v w) :
    ∃ (d : V → ℕ) (φ : ∀ x, Vec K (d (Q.s x)) →ₗ[K] Vec K (d (Q.t x))),
      IsQCertificate Q d φ F pos f v w := by
  obtain ⟨d, φ, hcert⟩ := h
  -- the certificate over `C` gives a point `b` in `C` (Section 5.1) ...
  obtain ⟨b, hrep, hb⟩ := exists_ansatzEqs_zero_of_isQCertificate Q d
    (fun i => (baseChange (F i) : FreeAlgebra C X)) pos (baseChange f) v w φ hcert
  -- ... which is a common zero of the equations of the ansatz over `K`
  obtain ⟨e, he, ρ, hρ⟩ := exists_algHom_of_zero (Set.range (ansatzEqs Q d F pos f v w)) b (by
    rintro _ ⟨k, rfl⟩
    rw [← hb k]
    rcases k with ⟨i, j, k⟩ | u
    · simp only [ansatzEqs, Ansatz.aeval_realizeMat, Ansatz.eval_realizeMat]
    · rw [Ansatz.eval_ansatzEqs_inr]
      simp only [ansatzEqs, map_prod, map_sub, map_one, map_mul, MvPolynomial.aeval_X,
        Ansatz.aeval_realizeMat])
  have : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
  refine ⟨fun p => d p * e,
    fun x => Matrix.toLin' (blk ρ (LinearMap.toMatrix' (genericRep Q d K v w x))),
    fun p => Nat.mul_pos (hcert.1 p) he, fun i => ?_, ?_⟩
  · -- the block matrices are a matrix zero of the `F i` on `Q`
    rw [transfer, blk_eq_zero ρ (M := realizeMat Q d (genericRep Q d K v w) (baseChange (F i))
      (pos i).1 (pos i).2) fun j k => hρ _ ⟨Sum.inl ⟨i, j, k⟩, rfl⟩, map_zero]
  · -- `ρ` does not kill all entries of `φ(f)`, otherwise it would map the product equation to `1`
    rw [transfer]
    obtain ⟨j, k, hjk⟩ : ∃ j k,
        ρ (realizeMat Q d (genericRep Q d K v w) (baseChange f) v w j k) ≠ 0 := by
      by_contra hc
      push Not at hc
      apply one_ne_zero (α := Matrix (Fin e) (Fin e) K)
      rw [← hρ _ ⟨Sum.inr (), rfl⟩]
      exact (map_prod_rabinowitsch ρ (fun j k => Sum.inr (j, k)) _ hc).symm
    intro h0
    exact blk_ne_zero ρ hjk (Matrix.toLin'.injective (h0.trans (map_zero _).symm))

end MatrixCertificates
