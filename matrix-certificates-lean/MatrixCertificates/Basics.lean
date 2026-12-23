import MatrixCertificates.Quiver

/-!
# Monomial basis, quotients, base change and commuting matrices

This file contains general definitions and facts about polynomials that the proofs of several
numbered results use: the monomial basis of the free algebra, the canonical map between two
quotients `K⟨X⟩/(F) → K⟨X⟩/(G)`, base change of coefficients, and evaluation of commutative
polynomials at commuting matrices with the commuting matrix zero set of Section 3.1. It
contains no numbered result of the paper.

## Main definitions
* `coeff`, `supp`: the coefficient of a word and the support of a noncommutative polynomial.
* `quotQuot`: the canonical map `K⟨X⟩/(F) → K⟨X⟩/(G)` if `F ⊆ (G)`, used in the proofs of
  Corollary 26 and Theorem 35.
* `baseChange`: the map `K⟨X⟩ → C⟨X⟩` for a commutative `K`-algebra `C`, used in the statements
  of Corollaries 13, 15 and 34 and of Theorem 42, and in the ansatz of Section 5.1.
* `cEval`: evaluation of commutative polynomials at a tuple of pairwise commuting square
  matrices.
* `IsCommMatrixZero`, `CommZeroSetSubset`: the commuting matrix zero set `𝒵ᶜ_K(H)` of
  Section 3.1 (after Definition 6, with `B = K`) and the inclusion `𝒵ᶜ_K(H) ⊆ 𝒵ᶜ_K(h)`, used in
  the statements of Corollary 7 and Theorem 12.

## Auxiliary lemmas
* The monomial basis (`equivMonoidAlgebraFreeMonoid_symm_of`, `basisFreeMonoid_apply`,
  `coeff_monomial`, `ext_coeff`, `mem_supp`, `sum_supp`, `span_range_monomial`,
  `mem_span_monomial_image`): a polynomial is determined by its coefficients and is the sum of
  its terms, the monomials span the free algebra, and a polynomial lies in the span of the
  monomials of a set `S` of words iff all its words lie in `S`. Used in the proofs of
  Proposition 18 (`Decidable.lean`), Corollary 34 (`FieldExt.lean`) and Theorem 35
  (`Paths.lean`).
* `evalMat_ι`: used in the proof of Proposition 18.
* `baseChange_ι`, `baseChange_monomial`, `evalMat_baseChange`: base change of variables and
  monomials, and evaluation of a base change at matrices over `C`; used in the proofs of
  Corollaries 13, 15 and 34 and (`baseChange_ι`) of Theorem 42.
* `cEval_X`, `cEval_unique`, `commute_of_algHom`: `cEval` is the unique `K`-algebra
  homomorphism `K[σ] → M_d(K)` with given values at the indeterminates, and every such
  homomorphism has commuting values there; used in the proofs of Corollaries 7 and 9, Lemma 11
  and Theorem 12 (`Commutative.lean`).

## Notes on the formalization
* Words are those of `Defs.lean`: a word is a `List X`, leftmost letter first, and
  `monomial R [x₁, …, xₖ] = x₁ ⋯ xₖ`.
* The commuting matrix zero set is formalized for matrices over the coefficient ring `K` itself
  (`B = K` in the paper), for an arbitrary set `H` of commutative polynomials in the
  indeterminates `σ`; `K` is a commutative ring. `IsCommMatrixZero` is stated for one size `d`,
  `CommZeroSetSubset` quantifies over all sizes `d ≥ 1`.
-/

namespace MatrixCertificates

open FreeAlgebra

universe u v w

/-! ## The monomial basis -/

section Monomials

variable {R : Type u} [CommRing R] {X : Type v}

theorem equivMonoidAlgebraFreeMonoid_symm_of (l : List X) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm
      (MonoidAlgebra.of R (FreeMonoid X) (FreeMonoid.ofList l)) = monomial R l := by
  induction l with
  | nil =>
    have : (FreeMonoid.ofList ([] : List X)) = 1 := rfl
    rw [this, map_one, map_one]
    simp [monomial]
  | cons x l ih =>
    have : FreeMonoid.ofList (x :: l) = FreeMonoid.of x * FreeMonoid.ofList l := rfl
    rw [this, map_mul, map_mul, ih, monomial_cons]
    congr 1
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]

/-- The monomial basis of Mathlib, in terms of `monomial`. -/
theorem basisFreeMonoid_apply (l : List X) :
    FreeAlgebra.basisFreeMonoid R X (FreeMonoid.ofList l) = monomial R l := by
  rw [← equivMonoidAlgebraFreeMonoid_symm_of]
  simp [FreeAlgebra.basisFreeMonoid, MonoidAlgebra.of_apply]

/-- The coefficient of the word `l` in a noncommutative polynomial. -/
noncomputable def coeff (l : List X) : FreeAlgebra R X →ₗ[R] R :=
  (FreeAlgebra.basisFreeMonoid R X).coord (FreeMonoid.ofList l)

theorem coeff_monomial [DecidableEq X] (l l' : List X) :
    coeff l (monomial R l') = if l' = l then 1 else 0 := by
  classical
  rw [coeff, ← basisFreeMonoid_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-- A noncommutative polynomial is determined by its coefficients. -/
theorem ext_coeff {f g : FreeAlgebra R X} (h : ∀ l, coeff l f = coeff l g) : f = g := by
  apply (FreeAlgebra.basisFreeMonoid R X).repr.injective
  ext m
  exact h (FreeMonoid.toList m)

/-- The support: the finite set of words that occur in `f` with a nonzero coefficient. -/
noncomputable def supp (f : FreeAlgebra R X) : Finset (List X) :=
  ((FreeAlgebra.basisFreeMonoid R X).repr f).support.map
    ⟨FreeMonoid.toList, FreeMonoid.toList.injective⟩

theorem mem_supp {f : FreeAlgebra R X} {l : List X} : l ∈ supp f ↔ coeff l f ≠ 0 := by
  simp only [supp, Finset.mem_map, Finsupp.mem_support_iff, Function.Embedding.coeFn_mk, coeff,
    Module.Basis.coord_apply]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact hm
  · intro h
    exact ⟨FreeMonoid.ofList l, h, rfl⟩

/-- Every noncommutative polynomial is the sum of its terms. -/
theorem sum_supp (f : FreeAlgebra R X) : f = ∑ l ∈ supp f, coeff l f • monomial R l := by
  classical
  apply ext_coeff
  intro l
  rw [map_sum]
  simp only [map_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' (supp f) l (fun l' => coeff l' f)]
  split_ifs with h
  · rfl
  · rw [mem_supp, not_not] at h
    exact h

/-- The monomials span the free algebra. -/
theorem span_range_monomial :
    Submodule.span R (Set.range (monomial R : List X → FreeAlgebra R X)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [sum_supp f]
  exact Submodule.sum_mem _ fun l _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

/-- A polynomial lies in the span of the monomials of a set `S` of words if and only if all its
words lie in `S`. -/
theorem mem_span_monomial_image {S : Set (List X)} {f : FreeAlgebra R X} :
    f ∈ Submodule.span R (monomial R '' S) ↔ ∀ l, coeff l f ≠ 0 → l ∈ S := by
  classical
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l', hl', rfl⟩ := hx
      intro l hl
      rw [coeff_monomial] at hl
      split_ifs at hl with h
      · exact h ▸ hl'
      · exact absurd rfl hl
    | zero => intro l hl; simp at hl
    | add x y _ _ hx hy =>
      intro l hl
      by_cases h : coeff l x = 0
      · apply hy
        rwa [map_add, h, zero_add] at hl
      · exact hx l h
    | smul a x _ hx =>
      intro l hl
      apply hx
      intro h
      apply hl
      rw [map_smul, h, smul_zero]
  · intro h
    rw [sum_supp f]
    exact Submodule.sum_mem _ fun l hl =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, h l (mem_supp.1 hl), rfl⟩)

theorem evalMat_ι {d : ℕ} (A : X → Matrix (Fin d) (Fin d) R) (x : X) :
    evalMat A (ι R x) = A x := by
  simp [evalMat]

end Monomials

/-! ## Quotients `K⟨X⟩/(F)` -/

section Quotients

variable {K : Type u} [Field K] {X : Type v}

/-- If `F ⊆ (G)`, there is a canonical map `K⟨X⟩/(F) → K⟨X⟩/(G)`. -/
noncomputable def quotQuot (F G : Set (FreeAlgebra K X)) (h : F ⊆ TwoSidedIdeal.span G) :
    Quot F →ₐ[K] Quot G :=
  quotLift F (quotMap G) fun f hf => (quotMap_eq_zero_iff G f).2 (h hf)

end Quotients

/-! ## Base change -/

section BaseChange

variable {K : Type u} [CommRing K] {C : Type w} [CommRing C] [Algebra K C] {X : Type v}

/-- A polynomial over `K`, viewed as a polynomial over a `K`-algebra `C`. -/
noncomputable def baseChange : FreeAlgebra K X →ₐ[K] FreeAlgebra C X :=
  FreeAlgebra.lift K (ι C)

@[simp]
theorem baseChange_ι (x : X) : (baseChange (ι K x) : FreeAlgebra C X) = ι C x := by
  simp [baseChange]

theorem baseChange_monomial (l : List X) :
    (baseChange (monomial K l) : FreeAlgebra C X) = monomial C l := by
  induction l with
  | nil => simp [monomial]
  | cons x l ih => rw [monomial_cons, map_mul, ih, baseChange_ι, monomial_cons]

/-- Evaluating the base change of `f` at matrices over `C` is the `K`-algebra homomorphism
`K⟨X⟩ → M_d(C)` given by these matrices. -/
theorem evalMat_baseChange {d : ℕ} (A : X → Matrix (Fin d) (Fin d) C) (f : FreeAlgebra K X) :
    evalMat A (baseChange f) = FreeAlgebra.lift K A f := by
  have h : ((evalMat A).restrictScalars K).comp (baseChange (K := K) (C := C)) =
      FreeAlgebra.lift K A := by
    apply FreeAlgebra.hom_ext
    funext x
    simp [evalMat]
  exact DFunLike.congr_fun h f

end BaseChange

/-! ## Commutative polynomials and commuting matrices (Section 3.1) -/

section Commuting

variable {K : Type u} [CommRing K] {σ : Type v}

open scoped IsMulCommutative in
/-- Evaluation of commutative polynomials at a tuple of pairwise commuting square matrices:
the unique `K`-algebra homomorphism `K[σ] → M_d(K)` with `x_i ↦ A i`
(see `cEval_X` and `cEval_unique`). -/
noncomputable def cEval {d : ℕ} (A : σ → Matrix (Fin d) (Fin d) K)
    (hA : ∀ i j, A i * A j = A j * A i) : MvPolynomial σ K →ₐ[K] Matrix (Fin d) (Fin d) K :=
  haveI : IsMulCommutative (Algebra.adjoin K (Set.range A)) :=
    Algebra.isMulCommutative_adjoin K (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact hA i j)
  (Algebra.adjoin K (Set.range A)).val.comp
    (MvPolynomial.aeval fun i => (⟨A i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin K (Set.range A)))

@[simp]
theorem cEval_X {d : ℕ} (A : σ → Matrix (Fin d) (Fin d) K)
    (hA : ∀ i j, A i * A j = A j * A i) (i : σ) : cEval A hA (MvPolynomial.X i) = A i := by
  simp [cEval]

theorem cEval_unique {d : ℕ} (A : σ → Matrix (Fin d) (Fin d) K)
    (hA : ∀ i j, A i * A j = A j * A i) (ρ : MvPolynomial σ K →ₐ[K] Matrix (Fin d) (Fin d) K)
    (hρ : ∀ i, ρ (MvPolynomial.X i) = A i) : ρ = cEval A hA := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [hρ, cEval_X]

/-- The values of a `K`-algebra homomorphism `K[σ] → M_d(K)` at the indeterminates commute. -/
theorem commute_of_algHom {d : ℕ} (ρ : MvPolynomial σ K →ₐ[K] Matrix (Fin d) (Fin d) K)
    (i j : σ) : ρ (MvPolynomial.X i) * ρ (MvPolynomial.X j) =
      ρ (MvPolynomial.X j) * ρ (MvPolynomial.X i) := by
  rw [← map_mul, ← map_mul, mul_comm]

/-- **Section 3.1, after Definition 6** (with `B = K`, for one size `d`): `A ∈ 𝒵ᶜ_K(H)`, that
is, `A` is a tuple of pairwise commuting square matrices on which all `h ∈ H`
vanish. -/
def IsCommMatrixZero {d : ℕ} (H : Set (MvPolynomial σ K)) (A : σ → Matrix (Fin d) (Fin d) K) :
    Prop :=
  ∃ hA : ∀ i j, A i * A j = A j * A i, ∀ h ∈ H, cEval A hA h = 0

/-- `𝒵ᶜ_K(H) ⊆ 𝒵ᶜ_K(h)`, for commuting square matrices of all sizes `d ≥ 1`. -/
def CommZeroSetSubset (H : Set (MvPolynomial σ K)) (h : MvPolynomial σ K) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ (A : σ → Matrix (Fin d) (Fin d) K) (hA : ∀ i j, A i * A j = A j * A i),
    (∀ g ∈ H, cEval A hA g = 0) → cEval A hA h = 0

end Commuting

end MatrixCertificates
