import MatrixCertificates.AlgModel

/-!
# The ansatz of Section 5.1, for the proofs of Corollary 34 and Theorem 42

This file sets up the commutative polynomial system of the ansatz for a `Q`-matrix certificate
with fixed dimensions `D` (Section 5.1) and proves that its solutions correspond to the
`Q`-matrix certificates with these dimensions. Over `ℚ` it also treats the systems with integer
coefficients that Algorithm 3 computes in line 1. The file contains no numbered result of the
paper. Its results are steps of the proof of Theorem 42 (`thm_completeness` in
`Completeness.lean`): "This certificate corresponds to a solution `b` of the system", and the
translation of a solution into a matrix representation (Algorithm 3, line 8). The proof of
Corollary 34 (`FieldExt.lean`) uses the system of the ansatz as the system of polynomial
equations for the matrix entries ("analogous to those for square matrices").

## Main definitions

Over an arbitrary field `K` (`F : ι → K⟨X⟩`, `f : K⟨X⟩`, points `b : AnsatzVar Q D v w → K`):
* `AnsatzVar Q D v w`: the unknowns `x_{i,j,k}` (entries of `φ(x_i)`, of size
  `d_{t(x_i)} × d_{s(x_i)}`) and one unknown `t_{j,k}` for every entry of `φ(f)`,
  `f ∈ K⟨X⟩_{v,w}`.
* `genericRep Q D K v w`: the symbolic matrices `φ(x_i) = (x_{i,j,k})_{j,k}` over
  `K[unknowns]` (the field is an explicit argument since it cannot be inferred).
* `repOfPoint Q D v w b`: the matrices over `K` given by a point `b`.
* `realizeMat`: the matrix of a realization `φ_{p,q}(g)`.
* `ansatzEqs Q D F pos f v w`: the equations of the ansatz in `K[unknowns]`: the entries of the
  matrices `φ(F i)`, and the single equation `∏_{j,k} (1 - t_{j,k} φ(f)_{j,k}) = 0` that
  encodes `φ(f) ≠ 0` by the Rabinowitsch trick.

Over `ℚ`:
* `IsIntegerAnsatzSystem`: a system `h_1, …, h_k` with integer coefficients for the ansatz
  (Algorithm 3, line 1): each equation of the ansatz multiplied by a nonzero integer that clears
  its denominators.

## Auxiliary lemmas

* `Ansatz.aeval_blockRep`, `Ansatz.aeval_realizeMat`: evaluating the symbolic matrix `φ(g)` at
  a point `b` with values in a field `L ⊇ K` gives the matrix of `g` for the representation over
  `L` given by `b` (by induction on the free algebra). Used in the proof of Corollary 34, and,
  through the case `L = K` (`Ansatz.eval_realizeMat`, with `Ansatz.baseChange_self`), in the
  rest of the file.
* `isQCertificate_of_ansatzEqs_zero`, `exists_ansatzEqs_zero_of_isQCertificate`: over a field,
  every solution of the system yields a `Q`-matrix certificate, and every `Q`-matrix certificate
  with the dimensions `D` arises from a solution (the correspondence stated in Section 5.1). The
  second is also used, over the extension field, in the proof of Corollary 34.
* `Ansatz.isRatZero_iff`: the rational zeros of an integer system for the ansatz are the
  solutions of the ansatz system over `ℚ`.
* `Ansatz.exists_int_multiple`, `exists_integerAnsatzSystem`: the denominators can be cleared,
  so integer systems for the ansatz exist. Theorem 42 (`thm_completeness`) is stated for every
  such system; this lemma shows that line 1 of Algorithm 3 can be carried out, so that the
  statement is not vacuous.
* `isQCertificate_of_ansatz_zero`, `exists_ansatz_zero_of_isQCertificate`: the same
  correspondence for the integer systems over `ℚ`. These two are used in `thm_completeness`.

## Notes on the formalization

* The paper states the ansatz for polynomials compatible with `Q`. Here the polynomials are
  arbitrary elements of `K⟨X⟩`, each with a given position (`pos i` for `F i`, `(v, w)` for
  `f`); compatibility with `Q` is not needed, since `realize` is defined for all polynomials
  (it is a block of the block representation). The index type `ι` of the family `F` need not be
  finite.
* The polynomials enter the symbolic evaluation through `baseChange : K⟨X⟩ → K[unknowns]⟨X⟩`.
* The dimensions `D` are arbitrary in the definitions; the condition `d_v ≥ 1` (`∀ p, 0 < D p`)
  is part of `IsQCertificate` and is therefore a hypothesis of
  `isQCertificate_of_ansatzEqs_zero`.
* In the converse direction the unknowns `t_{j,k}` are `1/φ(f)_{j₀,k₀}` at one nonzero entry and
  `0` elsewhere; over `ℚ` the point `b` is a zero of every integer system for the ansatz.
* The paper does not say how the denominators are cleared in Algorithm 3, line 1;
  `IsIntegerAnsatzSystem` admits any nonzero integer multiple of each equation, and the results
  hold for all such systems.
-/

namespace MatrixCertificates

open MvPolynomial FreeAlgebra

universe u v w

section
variable {X : Type v} {V : Type w} [DecidableEq V] (Q : XQuiver X V) (D : V → ℕ)

/-- The unknowns of the ansatz with dimensions `D` for a polynomial `f ∈ K⟨X⟩_{v,w}`: the entries
`x_{i,j,k}` of the matrices `φ(x_i)` and one unknown `t_{j,k}` for every entry of `φ(f)`. -/
abbrev AnsatzVar (v w : V) : Type v :=
  (Σ x : X, Fin (D (Q.t x)) × Fin (D (Q.s x))) ⊕ (Fin (D w) × Fin (D v))

/-- The symbolic matrix representation: `φ(x) = (x_{i,j,k})_{j,k}` over `K[unknowns]`. -/
noncomputable def genericRep (K : Type*) [Field K] (v w : V) :
    ∀ x, Vec (MvPolynomial (AnsatzVar Q D v w) K) (D (Q.s x)) →ₗ[MvPolynomial (AnsatzVar Q D v w) K]
      Vec (MvPolynomial (AnsatzVar Q D v w) K) (D (Q.t x)) :=
  fun x => Matrix.mulVecLin (Matrix.of fun j k => MvPolynomial.X (Sum.inl ⟨x, j, k⟩))

/-- The matrix representation over `K` given by a point `b`. -/
noncomputable def repOfPoint {K : Type*} [Field K] (v w : V) (b : AnsatzVar Q D v w → K) :
    ∀ x, Vec K (D (Q.s x)) →ₗ[K] Vec K (D (Q.t x)) :=
  fun x => Matrix.mulVecLin (Matrix.of fun j k => b (Sum.inl ⟨x, j, k⟩))

/-- The matrix of a realization. -/
noncomputable def realizeMat {R : Type u} [CommRing R]
    (φ : ∀ x, Vec R (D (Q.s x)) →ₗ[R] Vec R (D (Q.t x))) (g : FreeAlgebra R X) (p q : V) :
    Matrix (Fin (D q)) (Fin (D p)) R :=
  LinearMap.toMatrix' (realize Q D φ g p q)

/-- The index set of the equations: one for every entry of every `φ(F i)`, and one for the
non-vanishing condition. -/
abbrev AnsatzEq {ι : Type*} (pos : ι → V × V) : Type _ :=
  (Σ i : ι, Fin (D (pos i).2) × Fin (D (pos i).1)) ⊕ Unit

section Field

variable {K : Type*} [Field K]

namespace Ansatz

variable {Q D}

/-- `baseChange : K⟨X⟩ → K⟨X⟩` is the identity (used to prove `Ansatz.eval_realizeMat`). -/
theorem baseChange_self (g : FreeAlgebra K X) : (baseChange g : FreeAlgebra K X) = g := by
  induction g using FreeAlgebra.induction with
  | grade0 r => exact AlgHom.commutes _ r
  | grade1 x => exact baseChange_ι x
  | mul a c ha hc => rw [map_mul, ha, hc]
  | add a c ha hc => rw [map_add, ha, hc]

variable {L : Type*} [Field L] [Algebra K L]

/-- Specialization at the level of the block representation, at a point `b` with values in a
field `L ⊇ K` (used to prove `Ansatz.aeval_realizeMat`). -/
theorem aeval_blockRep (v w : V) (b : AnsatzVar Q D v w → L) (g : FreeAlgebra K X)
    (m : ∀ p, Vec (MvPolynomial (AnsatzVar Q D v w) K) (D p)) :
    (fun p j => aeval b (blockRep Q D (genericRep Q D K v w) (baseChange g) m p j)) =
      blockRep Q D (repOfPoint Q D v w b) (baseChange g) (fun p j => aeval b (m p j)) := by
  induction g using FreeAlgebra.induction generalizing m with
  | grade0 r =>
    funext p j
    rw [AlgHom.commutes, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K (MvPolynomial (AnsatzVar Q D v w) K)
        (FreeAlgebra (MvPolynomial (AnsatzVar Q D v w) K) X),
      IsScalarTower.algebraMap_apply K L (FreeAlgebra L X), AlgHom.commutes, AlgHom.commutes]
    simp [Module.algebraMap_end_apply]
  | grade1 x =>
    funext p j
    rw [baseChange_ι, baseChange_ι, blockRep_ι, blockRep_ι]
    by_cases hp : p = Q.t x
    · subst hp
      simp [genericRep, repOfPoint, Matrix.mulVec, dotProduct, map_sum]
    · simp [hp]
  | mul a c ha hc =>
    simp only [map_mul, Module.End.mul_apply]
    rw [ha, hc]
  | add a c ha hc =>
    funext p j
    have h1 := congrFun (congrFun (ha m) p) j
    have h2 := congrFun (congrFun (hc m) p) j
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, h1, h2]

theorem aeval_pi_single (v w : V) (b : AnsatzVar Q D v w → L) (p : V) (k : Fin (D p)) :
    (fun r i => aeval (R := K) b
      ((Pi.single p (Pi.single k 1) : ∀ r, Vec (MvPolynomial (AnsatzVar Q D v w) K) (D r)) r i)) =
      (Pi.single p (Pi.single k 1) : ∀ r, Vec L (D r)) := by
  funext r i
  by_cases hr : r = p
  · subst hr
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  · simp [hr]

/-- Specialization: evaluating the entries of the symbolic matrix `φ(g)` at a point `b` with
values in a field `L ⊇ K` gives the entries of the matrix `φ_b(g)` of the representation over
`L` given by `b`. -/
theorem aeval_realizeMat (v w : V) (b : AnsatzVar Q D v w → L) (g : FreeAlgebra K X) (p q : V)
    (j : Fin (D q)) (k : Fin (D p)) :
    aeval b (realizeMat Q D (genericRep Q D K v w) (baseChange g) p q j k) =
      realizeMat Q D (repOfPoint Q D v w b) (baseChange g) p q j k := by
  unfold realizeMat
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, realize_apply, realize_apply,
    ← aeval_pi_single (K := K) v w b p k]
  exact congrFun (congrFun (aeval_blockRep v w b g _) q) j

/-- `Ansatz.aeval_realizeMat` for a point `b` with values in `K`. -/
theorem eval_realizeMat (v w : V) (b : AnsatzVar Q D v w → K) (g : FreeAlgebra K X) (p q : V)
    (j : Fin (D q)) (k : Fin (D p)) :
    eval b (realizeMat Q D (genericRep Q D K v w) (baseChange g) p q j k) =
      realizeMat Q D (repOfPoint Q D v w b) g p q j k := by
  have h := aeval_realizeMat v w b g p q j k
  rwa [aeval_eq_eval, baseChange_self] at h

end Ansatz

variable {ι : Type*} (F : ι → FreeAlgebra K X) (pos : ι → V × V) (f : FreeAlgebra K X) (v w : V)

/-- **Section 5.1.** The equations of the ansatz over `K`: the entries of `φ(F i)`, and the
product `∏_{j,k} (1 - t_{j,k} φ(f)_{j,k})`. -/
noncomputable def ansatzEqs : AnsatzEq D pos → MvPolynomial (AnsatzVar Q D v w) K
  | Sum.inl ⟨i, j, k⟩ =>
      realizeMat Q D (genericRep Q D K v w) (baseChange (F i)) (pos i).1 (pos i).2 j k
  | Sum.inr _ =>
      ∏ j, ∏ k, (1 - MvPolynomial.X (Sum.inr (j, k)) *
        realizeMat Q D (genericRep Q D K v w) (baseChange f) v w j k)

namespace Ansatz

theorem eval_ansatzEqs_inr (b : AnsatzVar Q D v w → K) (u : Unit) :
    eval b (ansatzEqs Q D F pos f v w (Sum.inr u)) =
      ∏ j, ∏ k, (1 - b (Sum.inr (j, k)) * realizeMat Q D (repOfPoint Q D v w b) f v w j k) := by
  simp only [ansatzEqs, map_prod, map_sub, map_one, map_mul, eval_X, eval_realizeMat]

end Ansatz

/-- Over a field `K`, every solution of the ansatz system yields a `Q`-matrix certificate (as
stated in Section 5.1). Used, through `isQCertificate_of_ansatz_zero`, in the proof of
Theorem 42. -/
theorem isQCertificate_of_ansatzEqs_zero (hD : ∀ p, 0 < D p) (b : AnsatzVar Q D v w → K)
    (hb : ∀ e, eval b (ansatzEqs Q D F pos f v w e) = 0) :
    IsQCertificate Q D (repOfPoint Q D v w b) F pos f v w := by
  refine ⟨hD, fun i => ?_, fun h0 => ?_⟩
  · apply LinearMap.toMatrix'.injective
    rw [map_zero]
    ext j k
    have := hb (Sum.inl ⟨i, j, k⟩)
    simp only [ansatzEqs, Ansatz.eval_realizeMat] at this
    exact this
  · have := hb (Sum.inr ())
    rw [Ansatz.eval_ansatzEqs_inr] at this
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp this
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp hj
    have hM : realizeMat Q D (repOfPoint Q D v w b) f v w = 0 := by
      rw [realizeMat, h0, map_zero]
    rw [hM] at hk
    simp at hk

/-- Over a field `K`, every `Q`-matrix certificate with the dimensions `D` arises from a
solution of the ansatz system (as stated in Section 5.1). Used, through
`exists_ansatz_zero_of_isQCertificate`, in the proof of Theorem 42, and in the proof of
Corollary 34 (`qCertificate_of_extension`). -/
theorem exists_ansatzEqs_zero_of_isQCertificate
    (φ : ∀ x, Vec K (D (Q.s x)) →ₗ[K] Vec K (D (Q.t x)))
    (hcert : IsQCertificate Q D φ F pos f v w) :
    ∃ b : AnsatzVar Q D v w → K, repOfPoint Q D v w b = φ ∧
      ∀ e, eval b (ansatzEqs Q D F pos f v w e) = 0 := by
  classical
  obtain ⟨-, hzero, hne⟩ := hcert
  have hM : realizeMat Q D φ f v w ≠ 0 := by
    intro h0
    apply hne
    rw [← Matrix.toLin'_toMatrix' (realize Q D φ f v w)]
    rw [realizeMat] at h0
    rw [h0, map_zero]
  obtain ⟨j₀, k₀, hjk⟩ : ∃ j k, realizeMat Q D φ f v w j k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hM (Matrix.ext hc)
  let b : AnsatzVar Q D v w → K
    | Sum.inl ⟨x, j, k⟩ => LinearMap.toMatrix' (φ x) j k
    | Sum.inr e => if e = (j₀, k₀) then (realizeMat Q D φ f v w j₀ k₀)⁻¹ else 0
  have hrep : repOfPoint Q D v w b = φ := by
    funext x
    change Matrix.mulVecLin (LinearMap.toMatrix' (φ x)) = φ x
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  refine ⟨b, hrep, ?_⟩
  rintro (⟨i, j, k⟩ | u)
  · simp only [ansatzEqs, Ansatz.eval_realizeMat, hrep]
    rw [realizeMat, hzero i, map_zero, Matrix.zero_apply]
  · rw [Ansatz.eval_ansatzEqs_inr, hrep]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) (Finset.prod_eq_zero (Finset.mem_univ k₀) ?_)
    simp [b, hjk]

end Field

/-! ### Integer systems over `ℚ` (Algorithm 3, line 1) -/

section Rat

variable {ι : Type*} (F : ι → FreeAlgebra ℚ X) (pos : ι → V × V) (f : FreeAlgebra ℚ X) (v w : V)

/-- **Algorithm 3, line 1.** A system `h_1, …, h_k ∈ ℤ[unknowns]` for the ansatz: the equations
of the ansatz, each multiplied by a nonzero integer that clears its denominators. -/
def IsIntegerAnsatzSystem (h : AnsatzEq D pos → MvPolynomial (AnsatzVar Q D v w) ℤ) : Prop :=
  ∀ e, ∃ c : ℤ, c ≠ 0 ∧
    map (Int.castRingHom ℚ) (h e) = C (c : ℚ) * ansatzEqs Q D F pos f v w e

namespace Ansatz

/-- Every polynomial over `ℚ` becomes integral after multiplication by a nonzero integer. -/
theorem exists_int_multiple {σ : Type*} (P : MvPolynomial σ ℚ) :
    ∃ c : ℤ, c ≠ 0 ∧ ∃ H : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) H = C (c : ℚ) * P := by
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) P.coeffs
  refine ⟨c, nonZeroDivisors.coe_ne_zero c, ?_⟩
  have hmem : C ((c : ℤ) : ℚ) * P ∈ Set.range (map (Int.castRingHom ℚ) : MvPolynomial σ ℤ → _) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp ha
    rw [coeff_C_mul]
    have hn' : P.coeff n ≠ 0 := by
      intro h0
      exact (mem_support_iff.mp hn) (by rw [coeff_C_mul, h0, mul_zero])
    obtain ⟨z, hz⟩ := hc _ (coeff_mem_coeffs n hn')
    refine ⟨z, ?_⟩
    rw [← algebraMap_int_eq, hz, zsmul_eq_mul]
  exact hmem

theorem aeval_eq (h : AnsatzEq D pos → MvPolynomial (AnsatzVar Q D v w) ℤ)
    (hh : IsIntegerAnsatzSystem Q D F pos f v w h) (b : AnsatzVar Q D v w → ℚ)
    (e : AnsatzEq D pos) :
    ∃ c : ℤ, c ≠ 0 ∧ aeval b (h e) = c * eval b (ansatzEqs Q D F pos f v w e) := by
  obtain ⟨c, hc, he⟩ := hh e
  refine ⟨c, hc, ?_⟩
  rw [aeval_def, algebraMap_int_eq, ← eval_map, he, map_mul, eval_C]

theorem isRatZero_iff (h : AnsatzEq D pos → MvPolynomial (AnsatzVar Q D v w) ℤ)
    (hh : IsIntegerAnsatzSystem Q D F pos f v w h) (b : AnsatzVar Q D v w → ℚ) :
    IsRatZero h b ↔ ∀ e, eval b (ansatzEqs Q D F pos f v w e) = 0 := by
  refine forall_congr' fun e => ?_
  obtain ⟨c, hc, he⟩ := aeval_eq Q D F pos f v w h hh b e
  rw [he, mul_eq_zero, or_iff_right (by exact_mod_cast hc)]

end Ansatz

/-- Line 1 of Algorithm 3 can be carried out: the denominators of each equation of the ansatz can
be cleared, so an integer system for the ansatz exists. `thm_completeness` (Theorem 42) is stated
for every such system; this lemma shows that its hypothesis can be met. -/
theorem exists_integerAnsatzSystem :
    ∃ h : AnsatzEq D pos → MvPolynomial (AnsatzVar Q D v w) ℤ,
      IsIntegerAnsatzSystem Q D F pos f v w h := by
  choose c hc H hH using fun e => Ansatz.exists_int_multiple (ansatzEqs Q D F pos f v w e)
  exact ⟨H, fun e => ⟨c e, hc e, hH e⟩⟩

/-- For an integer system over `ℚ`, every rational solution of the system yields a `Q`-matrix
certificate (Algorithm 3, line 8). Corollary of `isQCertificate_of_ansatzEqs_zero`, used in the
proof of Theorem 42 (`thm_completeness`). -/
theorem isQCertificate_of_ansatz_zero (hD : ∀ p, 0 < D p)
    (h : AnsatzEq D pos → MvPolynomial (AnsatzVar Q D v w) ℤ)
    (hh : IsIntegerAnsatzSystem Q D F pos f v w h) (b : AnsatzVar Q D v w → ℚ)
    (hb : IsRatZero h b) : IsQCertificate Q D (repOfPoint Q D v w b) F pos f v w :=
  isQCertificate_of_ansatzEqs_zero Q D F pos f v w hD b
    ((Ansatz.isRatZero_iff Q D F pos f v w h hh b).mp hb)

/-- Step of the proof of Theorem 42 (`thm_completeness`; "This certificate corresponds to a
solution `b` of the system"): every `Q`-matrix certificate over `ℚ` with the dimensions `D`
arises from a rational solution of every integer system for the ansatz. Corollary of
`exists_ansatzEqs_zero_of_isQCertificate`. -/
theorem exists_ansatz_zero_of_isQCertificate
    (φ : ∀ x, Vec ℚ (D (Q.s x)) →ₗ[ℚ] Vec ℚ (D (Q.t x)))
    (hcert : IsQCertificate Q D φ F pos f v w) :
    ∃ b : AnsatzVar Q D v w → ℚ, repOfPoint Q D v w b = φ ∧
      ∀ h : AnsatzEq D pos → MvPolynomial (AnsatzVar Q D v w) ℤ,
        IsIntegerAnsatzSystem Q D F pos f v w h → IsRatZero h b := by
  obtain ⟨b, hrep, hb⟩ := exists_ansatzEqs_zero_of_isQCertificate Q D F pos f v w φ hcert
  exact ⟨b, hrep, fun h hh => (Ansatz.isRatZero_iff Q D F pos f v w h hh b).mpr hb⟩

end Rat

end

end MatrixCertificates
