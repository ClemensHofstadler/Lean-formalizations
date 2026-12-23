import MatrixCertificates.Basics

/-!
# Commuting matrix zeros: Corollaries 7 and 9, Lemma 11 and Theorem 12

This file formalizes the numbered results of Section 3.1 on commuting matrix zeros of
commutative polynomials `h_1, …, h_k ∈ K[x_1, …, x_n]`, in the order of the paper: the weak
commutative matrix Nullstellensatz (Corollary 7, `weak_matrix_nullstellensatz`), the matrix
version of the Rabinowitsch trick (Corollary 9, `comm_rabinowitsch`), the uniform bound on the
matrix size (Lemma 11, `uniform_bound`), and the strong commutative matrix Nullstellensatz
(Theorem 12, `strong_matrix_nullstellensatz`).

## Main definitions
* `EisenbudHochsterFormula C n`: the formula (*) of Eisenbud and Hochster (1979), used in the
  proof of Lemma 11. It is not formalized; it enters Lemma 11 and Theorem 12 as an explicit
  hypothesis.

## Main results
* `weak_matrix_nullstellensatz`: Corollary 7 (weak commutative matrix Nullstellensatz). Proved
  without hypotheses.
* `comm_rabinowitsch`: Corollary 9. Proved without hypotheses.
* `uniform_bound`: Lemma 11. Proved from the hypothesis `EisenbudHochsterFormula C n`.
* `strong_matrix_nullstellensatz`: Theorem 12 (strong commutative matrix Nullstellensatz).
  Proved from the hypothesis `EisenbudHochsterFormula (AlgebraicClosure K) n`, through Lemma 11
  over the algebraic closure of `K`.

## Auxiliary lemmas
The namespace `MatrixCertificates.Commutative` at the beginning of the file contains the steps
of these proofs and of the proof of Theorem 23 in `ModuleFinite.lean`:
* `Commutative.regRep`, `Commutative.regRep_eq_zero_iff`: the left regular representation of a
  finite-dimensional quotient `K[σ] ⧸ J`, whose kernel is `J`; used in the proof of Lemma 11.
* `Commutative.exists_cEval_eq`: every `K`-algebra homomorphism `K[σ] → M_d(K)` is a commuting
  evaluation; used in the proofs of Corollary 7, Lemma 11 and Theorem 12.
* `Commutative.cEval_eq_zero_of_mem_span`: the easy direction of Theorem 12.
* `Commutative.pos_of_ne_zero`: a matrix size is positive if there is a nonzero matrix of this
  size; used in the proofs of Lemma 11 and Theorem 12.
* `Commutative.rabinowitsch_ne_top`: the Rabinowitsch trick, `h ∉ √I` implies that
  `I + (1 - y h)` is proper; used in the proof of Corollary 9.
* `Commutative.mem_span_of_map_mem_span`: membership in `(H)` descends from an extension field
  of `K` to `K`; used in the proof of Theorem 12.
* `Commutative.exists_mapMatrix_factor`: a homomorphism from a finitely generated `K`-algebra
  into `M_d(L)` factors through `M_d(C)` for a finitely generated subalgebra `C ⊆ L`; used in
  the proofs of Theorem 12 and of Theorem 23.
* `Commutative.entrywise`, `Commutative.entrywise_ne_zero`: a homomorphism `C → M_e(K)` applied
  to every entry, `M_d(C) → M_{d e}(K)`, and a criterion for its value to be nonzero; used in
  the proofs of Theorem 12 and of Theorem 23.
* `Commutative.finite_quotient_pow`: `R ⧸ m ^ n` is finite-dimensional for a finitely generated
  commutative `K`-algebra `R` and a maximal ideal `m`; used in the proof of Lemma 11.

## Notes on the formalization
* Commuting matrix zeros are expressed with `cEval`, `IsCommMatrixZero` and `CommZeroSetSubset`
  of `Basics.lean`; matrix sizes are `d ≥ 1` (`0 < d`), as in the paper. "Regular" is `IsUnit`.
  The finite generating sets `h_1, …, h_k` of the paper are generalized to arbitrary sets `H`
  of polynomials; `I` is `Ideal.span H`.
* Corollaries 7 and 9 do not depend on any hypothesis. Lemma 11 and Theorem 12 rest on the
  formula (*) of Eisenbud and Hochster (1979), which is not formalized and is assumed as the
  hypothesis `EisenbudHochsterFormula C n` (with `C = AlgebraicClosure K` for Theorem 12).
* Corollaries 7 and 9: the proofs follow the paper. For Corollary 7 the common zero over the
  algebraic closure comes from Mathlib's Nullstellensatz (`vanishingIdeal_zeroLocus_eq_radical`
  with `AlgebraicClosure K`), the finite extension is the intermediate field
  `K(a_1, …, a_n)`, and the representation matrices are `Algebra.leftMulMatrix` with respect to
  `Module.finBasis`. For Corollary 9 the new indeterminate `y` is the last one of
  `K[x_1, …, x_n, y] = MvPolynomial (Fin (n + 1)) K`, and the polynomials of `K[x]` enter it via
  `rename Fin.castSucc`.
* Lemma 11: the hypothesis `EisenbudHochsterFormula C n` states, for every ideal `I`, the
  nontrivial inclusion `⋂_{m ⊇ I maximal} (I + m^e) ⊆ I` for some `e ≥ 1`. The paper bounds
  `dim_C C[x] ⧸ (I + m^e)` by the number `D` of monomials of degree `< e`. The bound here is
  the same, expressed as a dimension: `D = max 1 (dim_C C[x] ⧸ m₀^e)` with
  `m₀ = (x_1, …, x_n)`, and `dim_C C[x] ⧸ m₀^e` is the number of monomials of degree `< e`
  (this equality is not needed and not proved). The proof uses the surjection
  `C[x] ⧸ m₀^e → C[x] ⧸ (I + m^e)` induced by the translation `x_i ↦ x_i - a_i`; the bound is
  uniform in `m` and depends only on `I` (through `e`) and `n`.
* Theorem 12: the paper derives it from Lemma 11 over an algebraic closure `K̄` (Section 3.1,
  before Theorem 12), and the proof here does the same. It adds a step that the paper leaves
  implicit: if `h ∉ (H)` in `K[x]`, then the image of `h` is not in the ideal generated by the
  images of `H` in `K̄[x]` (`Commutative.mem_span_of_map_mem_span`). For the finite extension
  of `K` that contains the entries of the matrices, the proof takes the `K`-subalgebra `C` of
  `K̄` generated by these entries. It is finite-dimensional over `K` (and therefore a field,
  which the proof does not need); the representation matrices are `Algebra.leftMulMatrix` with
  respect to `Module.finBasis`, as in Corollary 7.
-/

namespace MatrixCertificates

open MvPolynomial

universe u

namespace Commutative

variable {K : Type u} [Field K] {σ : Type*}

/-- The left regular representation of `K[σ] ⧸ J` with respect to a basis, composed with the
quotient map. -/
noncomputable def regRep (J : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ J)] :
    MvPolynomial σ K →ₐ[K]
      Matrix (Fin (Module.finrank K (MvPolynomial σ K ⧸ J)))
        (Fin (Module.finrank K (MvPolynomial σ K ⧸ J))) K :=
  (Algebra.leftMulMatrix (Module.finBasis K (MvPolynomial σ K ⧸ J))).comp
    (Ideal.Quotient.mkₐ K J)

theorem regRep_eq_zero_iff (J : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ J)]
    (g : MvPolynomial σ K) : regRep J g = 0 ↔ g ∈ J := by
  rw [regRep, AlgHom.comp_apply,
    ← map_zero (Algebra.leftMulMatrix (Module.finBasis K (MvPolynomial σ K ⧸ J))),
    (Algebra.leftMulMatrix_injective _).eq_iff, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]

/-- Every `K`-algebra homomorphism `K[σ] → M_d(K)` is a commuting evaluation. -/
theorem exists_cEval_eq {d : ℕ} (ρ : MvPolynomial σ K →ₐ[K] Matrix (Fin d) (Fin d) K) :
    ∃ hA : ∀ i j, ρ (X i) * ρ (X j) = ρ (X j) * ρ (X i),
      cEval (fun i => ρ (X i)) hA = ρ :=
  ⟨commute_of_algHom ρ, (cEval_unique _ _ ρ fun _ => rfl).symm⟩

/-- The kernel of a commuting evaluation contains the ideal generated by its zeros. -/
theorem cEval_eq_zero_of_mem_span {d : ℕ} (A : σ → Matrix (Fin d) (Fin d) K)
    (hA : ∀ i j, A i * A j = A j * A i) (H : Set (MvPolynomial σ K))
    (hzero : ∀ g ∈ H, cEval A hA g = 0) {h : MvPolynomial σ K} (hh : h ∈ Ideal.span H) :
    cEval A hA h = 0 := by
  have : Ideal.span H ≤ RingHom.ker (cEval A hA) := by
    rw [Ideal.span_le]
    intro g hg
    exact (RingHom.mem_ker).2 (hzero g hg)
  exact (RingHom.mem_ker).1 (this hh)

/-- A positive dimension from a nonzero matrix. -/
theorem pos_of_ne_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) K} (hM : M ≠ 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0
    exact absurd (Subsingleton.elim _ _) hM
  · exact h0

/-- The Rabinowitsch trick in the proof of Corollary 9 (the direction used there): if `h ∉ √I`
for `I = (H) ⊆ K[x_1, …, x_n]`, then the ideal `I + (1 - y h)` of `K[x_1, …, x_n, y]` is proper.
The new indeterminate `y` is `X (Fin.last n)`, and `x_i` is `X (Fin.castSucc i)`. The proof maps
`x_i` to the class of `x_i` and `y` to the inverse of the class of `h` in the localization of
`K[x] ⧸ I` away from the class of `h`; this kills `I + (1 - y h)`, and the localization is not
zero since no power of `h` lies in `I`. -/
theorem rabinowitsch_ne_top {n : ℕ} (H : Set (MvPolynomial (Fin n) K))
    (h : MvPolynomial (Fin n) K) (hh : h ∉ (Ideal.span H).radical) :
    Ideal.span (rename Fin.castSucc '' H ∪ {1 - X (Fin.last n) * rename Fin.castSucc h}) ≠
      ⊤ := by
  let I := Ideal.span H
  let q := Ideal.Quotient.mk I h
  let S := Localization.Away q
  let φ : MvPolynomial (Fin (n + 1)) K →ₐ[K] S :=
    aeval (Fin.lastCases (IsLocalization.Away.invSelf q)
      fun i => algebraMap _ S (Ideal.Quotient.mk I (X i)))
  have hφ : ∀ g, φ (rename Fin.castSucc g) = algebraMap _ S (Ideal.Quotient.mk I g) := by
    have : φ.comp (rename Fin.castSucc) =
        (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K ⧸ I) S).comp
          (Ideal.Quotient.mkₐ K I) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [φ]
    intro g
    exact congrArg (· g) this
  intro htop
  have hle : Ideal.span (rename Fin.castSucc '' H ∪
      {1 - X (Fin.last n) * rename Fin.castSucc h}) ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    rintro _ (⟨g, hg, rfl⟩ | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, hφ, Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.subset_span hg), map_zero]
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, map_mul, hφ, aeval_X,
        Fin.lastCases_last, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
  have h1 : (1 : S) = 0 := by
    rw [← map_one φ]
    exact (RingHom.mem_ker).1 (hle (htop ▸ Submodule.mem_top))
  have : Subsingleton S := subsingleton_of_zero_eq_one h1.symm
  obtain ⟨m, hm⟩ := (IsLocalization.subsingleton_iff (M := Submonoid.powers q)).1 this
  apply hh
  refine ⟨m, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
  exact hm

/-- Step 2 of the proof of Theorem 12, which the paper leaves implicit: for a field extension
`L` of `K`, if the image of `h` under `K[σ] → L[σ]` lies in the ideal generated by the images
of `H`, then `h ∈ (H)`. The proof chooses a `K`-linear map `π : L → K` with `π(1) = 1` (a left
inverse of `K → L`) and applies it to the coefficients; the resulting additive map
`P : L[σ] → K[σ]` satisfies `P(q g) = P(q) g` for `g ∈ K[σ]` and `P(g) = g`, so it maps a
representation of the image of `h` to a representation of `h`. -/
theorem mem_span_of_map_mem_span {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
    {σ : Type*} (H : Set (MvPolynomial σ K)) {h : MvPolynomial σ K}
    (hh : map (algebraMap K L) h ∈ Ideal.span (map (algebraMap K L) '' H)) :
    h ∈ Ideal.span H := by
  classical
  -- a `K`-linear map `π : L → K` with `π ∘ algebraMap = id`
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap K L).injective)
  have hπ' : ∀ c : K, π (algebraMap K L c) = c := fun c => LinearMap.congr_fun hπ c
  -- `P : L[σ] → K[σ]` applies `π` to every coefficient
  let P : MvPolynomial σ L → MvPolynomial σ K := AddMonoidAlgebra.map (π : L →+ K)
  have hcoeff : ∀ m q, MvPolynomial.coeff m (P q) = π (MvPolynomial.coeff m q) :=
    fun _ _ => rfl
  have hzero : P 0 = 0 := AddMonoidAlgebra.map_zero _
  have hadd : ∀ q₁ q₂, P (q₁ + q₂) = P q₁ + P q₂ := AddMonoidAlgebra.map_add _
  have hmul : ∀ q g, P (q * map (algebraMap K L) g) = P q * g := by
    intro q g
    ext m
    rw [hcoeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MvPolynomial.coeff_map, hcoeff, mul_comm, ← Algebra.smul_def, π.map_smul, smul_eq_mul,
      mul_comm]
  have hone : P 1 = 1 := by
    ext m
    rw [hcoeff, MvPolynomial.coeff_one, MvPolynomial.coeff_one]
    split_ifs
    · rw [← map_one (algebraMap K L)]
      exact hπ' 1
    · exact map_zero π
  -- `P(q p) ∈ (H)` for every `p` in the ideal generated by the images of `H` and every `q`
  have key : ∀ p ∈ Ideal.span (map (algebraMap K L) '' H), ∀ q, P (q * p) ∈ Ideal.span H := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨g, hg, rfl⟩ := hp
      intro q
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span hg)
    | zero =>
      intro q
      rw [mul_zero, hzero]
      exact Ideal.zero_mem _
    | add p₁ p₂ _ _ h₁ h₂ =>
      intro q
      rw [mul_add, hadd]
      exact Ideal.add_mem _ (h₁ q) (h₂ q)
    | smul a p _ hp =>
      intro q
      rw [smul_eq_mul, ← mul_assoc]
      exact hp (q * a)
  have := key _ hh 1
  rwa [one_mul, ← one_mul (map (algebraMap K L) h), hmul, hone, one_mul] at this

/-- A `K`-algebra homomorphism `ι : A → M_d(L)` from a finitely generated `K`-algebra `A` into
matrices over a commutative `K`-algebra `L` factors through `M_d(C)`, where `C ⊆ L` is the
`K`-subalgebra generated by the entries of the images of finitely many generators of `A`. Used
in the proofs of Theorem 12 and of Theorem 23. -/
theorem exists_mapMatrix_factor {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
    [hA : Algebra.FiniteType K A] {L : Type*} [CommRing L] [Algebra K L] {d : ℕ}
    (ι : A →ₐ[K] Matrix (Fin d) (Fin d) L) :
    ∃ (C : Subalgebra K L) (_ : Algebra.FiniteType K C)
      (ι' : A →ₐ[K] Matrix (Fin d) (Fin d) C), ∀ y, C.val.mapMatrix (ι' y) = ι y := by
  classical
  obtain ⟨s, hs⟩ := hA.out
  -- `C` is generated by the entries of the matrices `ι y`, `y ∈ s`
  let S : Set L := (fun p : A × Fin d × Fin d => ι p.1 p.2.1 p.2.2) '' ((s : Set A) ×ˢ Set.univ)
  have hS : S.Finite := ((s.finite_toSet).prod Set.finite_univ).image _
  let C : Subalgebra K L := Algebra.adjoin K S
  -- `ι(A) ⊆ M_d(C)`
  have hT : ∀ M : Matrix (Fin d) (Fin d) L, (∀ i j, M i j ∈ C) → M ∈ (C.val.mapMatrix).range := by
    intro M hM
    exact ⟨Matrix.of fun i j => ⟨M i j, hM i j⟩, by ext i j; rfl⟩
  have hrange : ι.range ≤ (C.val.mapMatrix).range := by
    rw [← Algebra.map_top, ← hs, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    apply hT
    intro i j
    exact Algebra.subset_adjoin ⟨(y, i, j), ⟨hy, Set.mem_univ _⟩, rfl⟩
  have hinj : Function.Injective (C.val.mapMatrix : Matrix (Fin d) (Fin d) C →ₐ[K] _) := by
    intro M N h
    ext i j
    exact congrFun (congrFun h i) j
  refine ⟨C, Algebra.FiniteType.adjoin_of_finite hS,
    (AlgEquiv.ofInjective _ hinj).symm.toAlgHom.comp
      (ι.codRestrict (C.val.mapMatrix).range (fun y => hrange ⟨y, rfl⟩)), fun y => ?_⟩
  have h := AlgEquiv.ofInjective_apply (C.val.mapMatrix) hinj
    ((AlgEquiv.ofInjective _ hinj).symm (ι.codRestrict _ (fun y => hrange ⟨y, rfl⟩) y))
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

/-- Applying a `K`-algebra homomorphism `ρ : C → M_e(K)` to every entry of a matrix over `C`:
the homomorphism `M_d(C) → M_d(M_e(K)) ≅ M_{d e}(K)`. Used in the proofs of Theorem 12 and of
Theorem 23. -/
noncomputable def entrywise {K : Type*} [Field K] {C : Type*} [CommRing C] [Algebra K C]
    {e : ℕ} (ρ : C →ₐ[K] Matrix (Fin e) (Fin e) K) (d : ℕ) :
    Matrix (Fin d) (Fin d) C →ₐ[K] Matrix (Fin (d * e)) (Fin (d * e)) K :=
  (Matrix.reindexAlgEquiv K K finProdFinEquiv).toAlgHom.comp
    ((Matrix.compAlgEquiv (Fin d) (Fin e) K K).toAlgHom.comp ρ.mapMatrix)

/-- If `ρ` does not kill the entry `M i j`, then `entrywise ρ d` does not kill `M`. -/
theorem entrywise_ne_zero {K : Type*} [Field K] {C : Type*} [CommRing C] [Algebra K C]
    {e : ℕ} (ρ : C →ₐ[K] Matrix (Fin e) (Fin e) K) {d : ℕ} {M : Matrix (Fin d) (Fin d) C}
    {i j : Fin d} (h : ρ (M i j) ≠ 0) : entrywise ρ d M ≠ 0 := by
  intro h0
  apply h
  have h0' : (Matrix.reindexAlgEquiv K K finProdFinEquiv)
      ((Matrix.compAlgEquiv (Fin d) (Fin e) K K) (ρ.mapMatrix M)) = 0 := h0
  rw [EmbeddingLike.map_eq_zero_iff, EmbeddingLike.map_eq_zero_iff] at h0'
  have := congrFun (congrFun h0' i) j
  simpa using this

/-- If `R` is a finitely generated commutative `K`-algebra and `m` a maximal ideal, then
`R ⧸ m ^ n` is finite-dimensional over `K`: it is Noetherian of Krull dimension zero, hence
Artinian, and an Artinian algebra of finite type over a field is finite (Zariski's lemma). -/
theorem finite_quotient_pow {K : Type*} [Field K] (R : Type*) [CommRing R] [Algebra K R]
    [Algebra.FiniteType K R] (m : Ideal R) [hm : m.IsMaximal] (n : ℕ) :
    Module.Finite K (R ⧸ m ^ n) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have : Ring.KrullDimLE 0 (R ⧸ m ^ n) := by
    rw [Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]
    intro J hJ
    have hJp : J.IsPrime := hJ.1.1
    have hle : m ^ n ≤ J := hJ.1.2
    have : m ≤ J := hJp.le_of_pow_le hle
    rw [← (hm.eq_of_le hJp.ne_top this)]
    exact hm
  have : IsArtinianRing (R ⧸ m ^ n) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  exact Module.finite_of_isArtinianRing K (R ⧸ m ^ n)

end Commutative

open Commutative

/-- **Corollary 7** (weak commutative matrix Nullstellensatz): if the ideal generated by `H` is
proper, then `H` has a commuting matrix zero `A ∈ M_d(K)^n` with `d ≥ 1` such that each `A_i`
is regular or zero.
The proof follows the paper: a common zero `a ∈ K̄^n` of `H` over the algebraic closure `K̄`
(Mathlib's Nullstellensatz), the finite extension `L = K(a_1, …, a_n)` of degree `d`, and the
representation matrices `A_i` of the multiplications by `a_i` in `L` with respect to a basis of
`L` over `K`. -/
theorem weak_matrix_nullstellensatz {K : Type u} [Field K] {n : ℕ}
    (H : Set (MvPolynomial (Fin n) K)) (hH : Ideal.span H ≠ ⊤) :
    ∃ (d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) K), 0 < d ∧ IsCommMatrixZero H A ∧
      ∀ i, IsUnit (A i) ∨ A i = 0 := by
  -- a common zero `a` of `H` in the algebraic closure (weak Nullstellensatz)
  obtain ⟨a, ha⟩ : ∃ a : Fin n → AlgebraicClosure K, ∀ g ∈ Ideal.span H, aeval a g = 0 := by
    by_contra hc
    apply hH
    have h0 : zeroLocus (AlgebraicClosure K) (Ideal.span H) = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun a ha => hc ⟨a, ha⟩
    rw [← Ideal.radical_eq_top, ← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K),
      h0, vanishingIdeal_empty]
  -- the finite extension `L = K(a_1, …, a_n)` and the point `b` of `L^n` given by `a`
  let L := IntermediateField.adjoin K (Set.range a)
  have : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let b : Fin n → L := fun i => ⟨a i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have hb : L.val.comp (aeval b) = aeval a := MvPolynomial.algHom_ext fun i => by
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  -- the representation matrices `A_i` of the multiplications by the `a_i` in `L`; `A_i` is
  -- regular if `a_i ≠ 0` and zero otherwise, and `g(A) = 0` for `g ∈ H` since `g(a) = 0`
  let ρ := (Algebra.leftMulMatrix (Module.finBasis K L)).comp (aeval b)
  obtain ⟨hA, hc⟩ := exists_cEval_eq ρ
  refine ⟨_, fun i => ρ (X i), Module.finrank_pos, ⟨hA, fun g hg => ?_⟩, fun i => ?_⟩
  · have : aeval b g = 0 := by
      apply L.val.injective
      change L.val (aeval b g) = L.val 0
      rw [← AlgHom.comp_apply, hb, map_zero]
      exact ha g (Ideal.subset_span hg)
    rw [hc, AlgHom.comp_apply, this, map_zero]
  · by_cases hi : b i = 0
    · right
      change ρ (X i) = 0
      rw [AlgHom.comp_apply, aeval_X, hi, map_zero]
    · left
      change IsUnit (ρ (X i))
      rw [AlgHom.comp_apply, aeval_X]
      exact (isUnit_iff_ne_zero.2 hi).map _

/-- **Corollary 9**: if `h ∉ √I` for `I = (H)`, then there is a commuting matrix zero
`A ∈ M_d(K)^n` of `H` with `d ≥ 1`, each `A_i` regular or zero, and `h(A) ≠ 0`.
The proof follows the paper: by the Rabinowitsch trick (`Commutative.rabinowitsch_ne_top`) the
ideal `I + (1 - y h)` of `K[x_1, …, x_n, y]` is proper, Corollary 7 gives a commuting matrix
zero `(A_1, …, A_n, A_{n+1})` of it, and `I_d = A_{n+1} h(A)` shows `h(A) ≠ 0`. -/
theorem comm_rabinowitsch {K : Type u} [Field K] {n : ℕ} (H : Set (MvPolynomial (Fin n) K))
    (h : MvPolynomial (Fin n) K) (hh : h ∉ (Ideal.span H).radical) :
    ∃ (d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) K) (hA : ∀ i j, A i * A j = A j * A i),
      0 < d ∧ (∀ g ∈ H, cEval A hA g = 0) ∧ (∀ i, IsUnit (A i) ∨ A i = 0) ∧
      cEval A hA h ≠ 0 := by
  -- Corollary 7 applied to `I + (1 - y h)`, proper by the Rabinowitsch trick
  obtain ⟨d, A', hd, ⟨hA', hzero⟩, hreg⟩ :=
    weak_matrix_nullstellensatz _ (rabinowitsch_ne_top H h hh)
  let A : Fin n → Matrix (Fin d) (Fin d) K := fun i => A' (Fin.castSucc i)
  have hA : ∀ i j, A i * A j = A j * A i := fun i j => hA' _ _
  -- `A = (A_1, …, A_n)`; evaluating `g ∈ K[x]` at `A'` is evaluating it at `A`
  have hren : ∀ g, cEval A' hA' (rename Fin.castSucc g) = cEval A hA g := by
    have : (cEval A' hA').comp (rename Fin.castSucc) = cEval A hA :=
      cEval_unique A hA _ fun i => by rw [AlgHom.comp_apply, rename_X, cEval_X]
    intro g
    rw [← this, AlgHom.comp_apply]
  -- the generator `1 - y h` gives `I_d = A_{n+1} h(A)`
  have hone : 1 = A' (Fin.last n) * cEval A hA h := by
    have := hzero _ (Or.inr rfl)
    rwa [map_sub, map_one, map_mul, cEval_X, hren, sub_eq_zero] at this
  refine ⟨d, A, hA, hd, fun g hg => ?_, fun i => hreg _, fun h0 => ?_⟩
  · rw [← hren]
    exact hzero _ (Or.inl ⟨g, hg, rfl⟩)
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [h0, mul_zero] at hone
    exact one_ne_zero hone

/-- The formula (*) of Eisenbud and Hochster (1979), quoted in the proof of Lemma 11: for every
ideal `I` of `C[x_1, …, x_n]` there is `e ≥ 1` with `I = ⋂_{m ⊇ I maximal} (I + m^e)`. Only the
nontrivial inclusion `⊇` is stated. This result is not formalized; it is used only as a
hypothesis of `uniform_bound` (Lemma 11). -/
def EisenbudHochsterFormula (C : Type u) [Field C] (n : ℕ) : Prop :=
  ∀ I : Ideal (MvPolynomial (Fin n) C), ∃ e : ℕ, 1 ≤ e ∧ ∀ h : MvPolynomial (Fin n) C,
    (∀ m : Ideal (MvPolynomial (Fin n) C), m.IsMaximal → I ≤ m → h ∈ I ⊔ m ^ e) → h ∈ I

/-- **Lemma 11**, proved from the hypothesis `EisenbudHochsterFormula C n`: over an
algebraically closed field `C` there is a bound `D ≥ 1`, depending only on `I = (H)`, such that
every `h ∉ I` has a commuting matrix certificate `A ∈ M_d(C)^n` with `1 ≤ d ≤ D`.
The bound is `D = max 1 (dim_C C[x] ⧸ m₀^e)` with `m₀ = (x_1, …, x_n)`. This is the bound of
the paper, expressed as a dimension: `dim_C C[x] ⧸ m₀^e` is the number of monomials of degree
`< e` (this equality is not needed and not proved). The proof uses the surjection
`C[x] ⧸ m₀^e → C[x] ⧸ (I + m^e)` induced by the translation `x_i ↦ x_i - a_i`. -/
theorem uniform_bound {C : Type u} [Field C] [IsAlgClosed C] {n : ℕ}
    (hEH : EisenbudHochsterFormula C n) (H : Set (MvPolynomial (Fin n) C)) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ h : MvPolynomial (Fin n) C, h ∉ Ideal.span H →
      ∃ (d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) C) (hA : ∀ i j, A i * A j = A j * A i),
        0 < d ∧ d ≤ D ∧ (∀ g ∈ H, cEval A hA g = 0) ∧ cEval A hA h ≠ 0 := by
  obtain ⟨e, -, he⟩ := hEH (Ideal.span H)
  let m0 : Ideal (MvPolynomial (Fin n) C) := vanishingIdeal C {(0 : Fin n → C)}
  have hm0 : m0.IsMaximal := isMaximal_iff_eq_vanishingIdeal_singleton.2 ⟨0, rfl⟩
  have hfin0 : Module.Finite C (MvPolynomial (Fin n) C ⧸ m0 ^ e) :=
    finite_quotient_pow _ m0 e
  refine ⟨max 1 (Module.finrank C (MvPolynomial (Fin n) C ⧸ m0 ^ e)), le_max_left _ _,
    fun h hh => ?_⟩
  have hex : ∃ m : Ideal (MvPolynomial (Fin n) C), m.IsMaximal ∧ Ideal.span H ≤ m ∧
      h ∉ Ideal.span H ⊔ m ^ e := by
    by_contra hc
    push Not at hc
    exact hh (he h fun m hm hle => hc m hm hle)
  obtain ⟨m, hm, hle, hnot⟩ := hex
  obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hm
  let J := Ideal.span H ⊔ (vanishingIdeal C {x} : Ideal (MvPolynomial (Fin n) C)) ^ e
  -- the translation `ψ : x_i ↦ x_i - x i` and its inverse `ψ'`
  let ψ : MvPolynomial (Fin n) C →ₐ[C] MvPolynomial (Fin n) C :=
    aeval fun i => X i - MvPolynomial.C (x i)
  let ψ' : MvPolynomial (Fin n) C →ₐ[C] MvPolynomial (Fin n) C :=
    aeval fun i => X i + MvPolynomial.C (x i)
  have hψψ' : ψ.comp ψ' = AlgHom.id C _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [ψ, ψ']
  have hψsurj : Function.Surjective ψ := fun p =>
    ⟨ψ' p, by rw [← AlgHom.comp_apply, hψψ', AlgHom.id_apply]⟩
  have hev : (aeval x).comp ψ = aeval (0 : Fin n → C) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [ψ]
  have hmap : Ideal.map ψ m0 ≤ vanishingIdeal C {x} := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, mem_vanishingIdeal_singleton_iff, ← AlgHom.comp_apply, hev]
    exact (mem_vanishingIdeal_singleton_iff _ _).1 hp
  have hmapJ : ∀ p ∈ m0 ^ e, (Ideal.Quotient.mkₐ C J).comp ψ p = 0 := by
    intro p hp
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    have h1 : ψ p ∈ Ideal.map ψ (m0 ^ e) := Ideal.mem_map_of_mem _ hp
    rw [Ideal.map_pow] at h1
    exact Ideal.mem_sup_right (Ideal.pow_right_mono hmap e h1)
  let φ := Ideal.Quotient.liftₐ (m0 ^ e) ((Ideal.Quotient.mkₐ C J).comp ψ) hmapJ
  have hφ : Function.Surjective φ := by
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective C J q
    obtain ⟨r, rfl⟩ := hψsurj p
    exact ⟨Ideal.Quotient.mk _ r, rfl⟩
  have hfin : Module.Finite C (MvPolynomial (Fin n) C ⧸ J) :=
    Module.Finite.of_surjective φ.toLinearMap hφ
  have hdim : Module.finrank C (MvPolynomial (Fin n) C ⧸ J) ≤
      Module.finrank C (MvPolynomial (Fin n) C ⧸ m0 ^ e) :=
    LinearMap.finrank_le_finrank_of_surjective (f := φ.toLinearMap) hφ
  obtain ⟨hA, hc⟩ := exists_cEval_eq (regRep J)
  have hne : cEval (fun i => regRep J (X i)) hA h ≠ 0 := by
    rw [hc, Ne, regRep_eq_zero_iff]
    exact hnot
  refine ⟨_, fun i => regRep J (X i), hA, pos_of_ne_zero hne, le_max_of_le_right hdim,
    fun g hg => ?_, hne⟩
  rw [hc, regRep_eq_zero_iff]
  exact Ideal.mem_sup_left (Ideal.subset_span hg)

/-- **Theorem 12** (strong commutative matrix Nullstellensatz), proved from the hypothesis
`EisenbudHochsterFormula (AlgebraicClosure K) n`: for every field `K`,
`𝒵ᶜ_K(H) ⊆ 𝒵ᶜ_K(h)` if and only if `h ∈ (H)`.
The proof follows the paper: if `h ∉ (H)`, Lemma 11 over the algebraic closure `K̄` gives
commuting matrices `Ā` over `K̄` with `g(Ā) = 0` for `g ∈ H` and `h(Ā) ≠ 0`. Their entries lie
in a finite-dimensional `K`-subalgebra `C` of `K̄`, and replacing every entry by its
representation matrix with respect to a basis of `C` over `K` gives commuting matrices `A` over
`K` with the same properties. The converse is `Commutative.cEval_eq_zero_of_mem_span`. -/
theorem strong_matrix_nullstellensatz {K : Type u} [Field K] {n : ℕ}
    (hEH : EisenbudHochsterFormula (AlgebraicClosure K) n)
    (H : Set (MvPolynomial (Fin n) K)) (h : MvPolynomial (Fin n) K) :
    CommZeroSetSubset H h ↔ h ∈ Ideal.span H := by
  refine ⟨fun hsub => ?_, fun hh d _ A hA hzero => cEval_eq_zero_of_mem_span A hA H hzero hh⟩
  by_contra hh
  -- the image of `h` in `K̄[x]` is not in the ideal generated by the images of `H`
  let φ := map (σ := Fin n) (algebraMap K (AlgebraicClosure K))
  have hh' : φ h ∉ Ideal.span (φ '' H) := fun h' => hh (mem_span_of_map_mem_span H h')
  -- Lemma 11 over `K̄`: a commuting matrix zero `Ā` of the images of `H` with `h(Ā) ≠ 0`
  obtain ⟨D, -, hD⟩ := uniform_bound hEH (φ '' H)
  obtain ⟨d, Ā, hĀ, -, -, hzero, hne⟩ := hD _ hh'
  -- the `K`-algebra homomorphism `ι : K[x] → M_d(K̄)`, `g ↦ g(Ā)`
  let ι : MvPolynomial (Fin n) K →ₐ[K] Matrix (Fin d) (Fin d) (AlgebraicClosure K) :=
    ((cEval Ā hĀ).restrictScalars K).comp (mapAlgHom (Algebra.ofId K _))
  have hι : ∀ g, ι g = cEval Ā hĀ (φ g) := fun _ => rfl
  -- the entries lie in a finitely generated subalgebra `C` of `K̄`, which is finite-dimensional
  -- over `K` since `K̄` is algebraic over `K`
  obtain ⟨C, _, ι', hι'⟩ := exists_mapMatrix_factor ι
  have : Algebra.IsIntegral K C := ⟨fun x =>
    (isIntegral_algHom_iff C.val Subtype.val_injective).1 (Algebra.IsIntegral.isIntegral _)⟩
  have : Module.Finite K C := Algebra.IsIntegral.finite
  -- the representation matrices `ρ : C → M_e(K)` with respect to a basis of `C`; replacing
  -- every entry by its representation matrix gives commuting matrices `A` over `K`
  let ρ := Algebra.leftMulMatrix (Module.finBasis K C)
  obtain ⟨hA, hc⟩ := exists_cEval_eq ((entrywise ρ d).comp ι')
  have hι'0 : ∀ g, ι g = 0 → ι' g = 0 := fun g h0 => by
    ext i j
    simpa using congrFun (congrFun ((hι' g).trans h0) i) j
  -- `h(A) ≠ 0`, since some entry of `h(Ā)` is not zero and `ρ` is injective
  obtain ⟨i, j, hij⟩ : ∃ i j, ι' h i j ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : ι' h = 0 := Matrix.ext fun i j => hc i j
    exact hne (by rw [← hι, ← hι', h0, map_zero])
  have hρ : ρ (ι' h i j) ≠ 0 := fun h0 =>
    hij (Algebra.leftMulMatrix_injective _ (h0.trans (map_zero ρ).symm))
  have hne' := entrywise_ne_zero ρ hρ
  apply hne'
  -- `A` is a zero of `H`, so `h(A) = 0` by the hypothesis, a contradiction
  rw [← AlgHom.comp_apply, ← hc]
  refine hsub _ (pos_of_ne_zero hne') _ hA fun g hg => ?_
  rw [hc, AlgHom.comp_apply, hι'0 g (by rw [hι]; exact hzero _ ⟨g, hg, rfl⟩), map_zero]

end MatrixCertificates
