import MatrixCertificates.Quiver

/-!
# Theorem 32: soundness of `Q`-matrix certificates

This file proves Theorem 32 of the paper (soundness of `Q`-matrix certificates over an arbitrary
commutative ring `R`): the main statement `soundness` and its two consequences
`soundness_certificate` and `soundness_proper`. The proof is the one given in the paper: the
modules `R^{d_v}` are replaced by `W^{d_v}`, where `W = R[λ]` is the polynomial ring in one
indeterminate, regarded as an `R`-module, and identified with `W` by the isomorphisms
`θ_d : W^d → W, (p_1, …, p_d) ↦ ∑_i λ^{i-1} p_i(λ^d)`. Everything is proved outright; no result
from the literature enters as a hypothesis.

## Main definitions
* `thetaLin`, `thetaEquiv`: the map `θ_d`, and `θ_d` as an isomorphism for `d ≥ 1`.
* `polyAct`: a matrix `A ∈ R^{d×e}` acting on `W^e → W^d`.
* `polyRep`: the representation `Ψ : R⟨X⟩ → End_R(W)` of the proof.

## Main results
* `soundness`: Theorem 32, main statement. Proved.
* `soundness_certificate`: Theorem 32 (1). Proved.
* `soundness_proper`: Theorem 32 (2). Proved.

## Auxiliary lemmas
All of them are steps of the proof of `soundness`.
* `thetaLin_apply`, `coeff_thetaLin`, `coeff_thetaLin_mul_add`, `thetaLin_bijective`: `θ_d` is
  bijective for `d ≥ 1`.
* `polyAct_apply`, `polyAct_comp`, `polyAct_id`, `polyAct_add`, `polyAct_smul`,
  `polyAct_zero`: `polyAct` respects composition, identities and the linear structure.
* `polyAct_const`, `polyAct_eq_zero_iff`: a matrix is determined by its action on `W^e`.
* `polyRep_apply`: `Ψ(g) = α_w ∘ φ_{v,w}(g) ∘ α_v⁻¹` for compatible `g`, Equation (2) of the
  paper.

## Notes on the formalization
* In Lean, vector indices start at `0`, so `θ_d p = ∑_i λ^i p_i(λ^d)` for `i : Fin d`.
* Matrices are given as linear maps `R^e → R^d`, as in `Defs.lean`.
* The generators are an arbitrary family `F : ι → R⟨X⟩` (finite in the paper), each with a
  given position `pos i = (source, target)` at which it is compatible with `Q`; `X` and the
  vertex type `V` are arbitrary types.
* `soundness_proper` takes a vertex `v` as an argument; the paper chooses "any `v ∈ V`".
  If `V` is empty, there are no compatible generators with a position, so the ideal is `(0)`.
-/

namespace MatrixCertificates

open FreeAlgebra Polynomial

universe u v w

variable {R : Type u} [CommRing R]

/-! ### The isomorphisms `θ_d : W^d → W` -/

/-- `θ_d : W^d → W, p ↦ ∑_i λ^i p_i(λ^d)`. -/
noncomputable def thetaLin (R : Type u) [CommRing R] (n : ℕ) : (Fin n → R[X]) →ₗ[R] R[X] where
  toFun p := ∑ i : Fin n, X ^ (i : ℕ) * expand R n (p i)
  map_add' p q := by
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Pi.smul_apply, map_smul, mul_smul_comm, Finset.smul_sum, RingHom.id_apply]

theorem thetaLin_apply (n : ℕ) (p : Fin n → R[X]) :
    thetaLin R n p = ∑ i : Fin n, X ^ (i : ℕ) * expand R n (p i) := rfl

/-- The coefficient of `λ^k` in `θ_d p` is the coefficient of `λ^{⌊k/d⌋}` in `p_{k mod d}`. -/
theorem coeff_thetaLin (n : ℕ) [NeZero n] (p : Fin n → R[X]) (k : ℕ) :
    (thetaLin R n p).coeff k =
      (p ⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩).coeff (k / n) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [thetaLin_apply, finsetSum_coeff,
    Finset.sum_eq_single (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n)]
  · -- the summand `i = k mod d`
    have hk : k - k % n = n * (k / n) := by
      have := Nat.mod_add_div k n
      omega
    rw [coeff_X_pow_mul', if_pos (Nat.mod_le k n), coeff_expand hn, if_pos (Nat.dvd_sub_mod k),
      hk, Nat.mul_div_cancel_left _ hn]
  · -- the other summands vanish: `d ∣ k - i` and `i < d` imply `i = k mod d`
    intro i _ hi
    rw [coeff_X_pow_mul']
    split_ifs with h1
    · rw [coeff_expand hn, if_neg]
      rintro ⟨c, hc⟩
      apply hi
      ext
      have hk : k = (i : ℕ) + n * c := by omega
      simp only [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    · rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The coefficient of `λ^{d m + i}` in `θ_d p` is the coefficient of `λ^m` in `p_i`. -/
theorem coeff_thetaLin_mul_add (n : ℕ) [NeZero n] (p : Fin n → R[X]) (m : ℕ) (i : Fin n) :
    (thetaLin R n p).coeff (n * m + i) = (p i).coeff m := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : (⟨(n * m + i) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
    ext
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have h2 : (n * m + i) / n = m := by
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, add_zero]
  rw [coeff_thetaLin, h1, h2]

/-- `θ_d` is bijective for `d ≥ 1`: every polynomial can be written uniquely in this form. -/
theorem thetaLin_bijective (n : ℕ) [NeZero n] : Function.Bijective (thetaLin R n) := by
  refine ⟨fun p q h => ?_, fun q => ?_⟩
  · -- uniqueness: the coefficients of `p_i` are coefficients of `θ_d p`
    funext i
    ext m
    rw [← coeff_thetaLin_mul_add n p m i, ← coeff_thetaLin_mul_add n q m i, h]
  · -- existence: collect the terms of `q` according to the remainder of their exponents mod `d`
    refine ⟨fun i => ∑ m ∈ Finset.range (q.natDegree + 1),
      Polynomial.monomial m (q.coeff (n * m + i)), ?_⟩
    ext k
    rw [coeff_thetaLin, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Nat.div_add_mod]
    split_ifs with h
    · rfl
    · have : k / n ≤ k := Nat.div_le_self k n
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- `θ_d` as an isomorphism of `R`-modules (`d ≥ 1`). -/
noncomputable def thetaEquiv (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    (Fin n → R[X]) ≃ₗ[R] R[X] :=
  LinearEquiv.ofBijective (thetaLin R n) (thetaLin_bijective n)

/-! ### Matrices acting on column vectors of polynomials -/

/-- A matrix `A ∈ R^{d×e}` (given as the linear map `L : R^e → R^d`) defines the `R`-linear map
`W^e → W^d, ω ↦ A ω`. -/
noncomputable def polyAct {d e : ℕ} (L : Vec R e →ₗ[R] Vec R d) :
    (Fin e → R[X]) →ₗ[R] (Fin d → R[X]) :=
  (Matrix.mulVecLin ((LinearMap.toMatrix' L).map (C : R →+* R[X]))).restrictScalars R

theorem polyAct_apply {d e : ℕ} (L : Vec R e →ₗ[R] Vec R d) (ω : Fin e → R[X]) :
    polyAct L ω = Matrix.mulVec ((LinearMap.toMatrix' L).map (C : R →+* R[X])) ω := rfl

theorem polyAct_comp {c d e : ℕ} (L : Vec R d →ₗ[R] Vec R c) (M : Vec R e →ₗ[R] Vec R d) :
    polyAct (L ∘ₗ M) = polyAct L ∘ₗ polyAct M := by
  apply LinearMap.ext
  intro ω
  rw [LinearMap.comp_apply, polyAct_apply, polyAct_apply, polyAct_apply,
    LinearMap.toMatrix'_comp, Matrix.map_mul, Matrix.mulVec_mulVec]

theorem polyAct_id (d : ℕ) : polyAct (LinearMap.id : Vec R d →ₗ[R] Vec R d) = LinearMap.id := by
  apply LinearMap.ext
  intro ω
  rw [polyAct_apply, LinearMap.toMatrix'_id, Matrix.map_one _ (map_zero C) (map_one C),
    Matrix.one_mulVec, LinearMap.id_apply]

theorem polyAct_add {d e : ℕ} (L M : Vec R e →ₗ[R] Vec R d) :
    polyAct (L + M) = polyAct L + polyAct M := by
  apply LinearMap.ext
  intro ω
  rw [LinearMap.add_apply, polyAct_apply, polyAct_apply, polyAct_apply, map_add,
    Matrix.map_add _ (map_add C), Matrix.add_mulVec]

theorem polyAct_smul {d e : ℕ} (c : R) (L : Vec R e →ₗ[R] Vec R d) :
    polyAct (c • L) = c • polyAct L := by
  apply LinearMap.ext
  intro ω
  funext i
  simp only [LinearMap.smul_apply, polyAct_apply, map_smul, Pi.smul_apply, Matrix.mulVec,
    dotProduct, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, C_mul, Finset.smul_sum,
    smul_eq_C_mul, mul_assoc]

theorem polyAct_zero {d e : ℕ} : polyAct (0 : Vec R e →ₗ[R] Vec R d) = 0 := by
  apply LinearMap.ext
  intro ω
  rw [polyAct_apply, map_zero, Matrix.map_zero _ (map_zero C), Matrix.zero_mulVec,
    LinearMap.zero_apply]

/-- `A` is determined by its action on `W^e`, since `R^e ⊆ W^e`. -/
theorem polyAct_const {d e : ℕ} (L : Vec R e →ₗ[R] Vec R d) (m : Vec R e) :
    polyAct L (fun j => C (m j)) = fun i => C (L m i) := by
  funext i
  rw [polyAct_apply, ← LinearMap.toMatrix'_mulVec L m, RingHom.map_mulVec]
  rfl

theorem polyAct_eq_zero_iff {d e : ℕ} (L : Vec R e →ₗ[R] Vec R d) :
    polyAct L = 0 ↔ L = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ polyAct_zero⟩
  apply LinearMap.ext
  intro m
  funext i
  have h1 := congr_fun (polyAct_const L m) i
  rw [h, LinearMap.zero_apply, Pi.zero_apply, eq_comm, C_eq_zero] at h1
  exact h1

/-! ### The representation `Ψ` and Equation (2) -/

variable {X : Type v} {V : Type w} [DecidableEq V]

section Poly

variable (Q : XQuiver X V) (d : V → ℕ) [∀ p, NeZero (d p)]
  (φ : ∀ x, Vec R (d (Q.s x)) →ₗ[R] Vec R (d (Q.t x)))

/-- `Ψ : R⟨X⟩ → End_R(W)` with `Ψ(x) = α_{t x} ∘ φ(x) ∘ α_{s x}⁻¹`, where `α_p = θ_{d p}`. -/
noncomputable def polyRep : FreeAlgebra R X →ₐ[R] Module.End R R[X] :=
  FreeAlgebra.lift R fun x =>
    (thetaEquiv R (d (Q.t x))).toLinearMap ∘ₗ polyAct (φ x) ∘ₗ
      (thetaEquiv R (d (Q.s x))).symm.toLinearMap

/-- `Ψ(g) = α_w ∘ φ_{v,w}(g) ∘ α_v⁻¹` for `g ∈ R⟨X⟩_{v,w}`: the main step of the proof of
`soundness` (Equation (2) in the proof of Theorem 32 in the paper). -/
theorem polyRep_apply {g : FreeAlgebra R X} {p q : V} (hg : g ∈ Q.compat R p q) :
    polyRep Q d φ g = (thetaEquiv R (d q)).toLinearMap ∘ₗ polyAct (realize Q d φ g p q) ∘ₗ
      (thetaEquiv R (d p)).symm.toLinearMap := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨l, hl, rfl⟩ := hg
    induction l generalizing q with
    | nil =>
      -- the empty path: `Ψ(1) = id_W = α_p ∘ φ_{p,p}(1) ∘ α_p⁻¹`
      have h : p = q := hl
      subst h
      rw [monomial_nil, map_one, realize_one, polyAct_id]
      apply LinearMap.ext
      intro ω
      simp
    | cons x l ih =>
      -- a nonempty path: the isomorphism `α_{s x}` at the inner vertex cancels
      obtain ⟨hl, rfl⟩ := hl
      rw [monomial_cons, map_mul, ih hl, realize_mul Q d φ (mem_compat_of_isPath hl), realize_ι,
        polyAct_comp]
      apply LinearMap.ext
      intro ω
      simp [polyRep]
  | zero => rw [map_zero, realize_zero, polyAct_zero, LinearMap.zero_comp, LinearMap.comp_zero]
  | add a b _ _ ha hb =>
    rw [map_add, ha, hb, realize_add, polyAct_add, LinearMap.add_comp, LinearMap.comp_add]
  | smul c a _ ha =>
    rw [map_smul, ha, realize_smul, polyAct_smul, LinearMap.smul_comp, LinearMap.comp_smul]

end Poly

/-- **Theorem 32**, main statement: if `φ` is a matrix zero on `Q` of generators `F i`
compatible with `Q`, then `φ_{v,w}(g) = 0` for all `g ∈ (F) ∩ R⟨X⟩_{v,w}`. The proof is that of
the paper, with `W = R[λ]`. -/
theorem soundness (Q : XQuiver X V) (d : V → ℕ) (hd : ∀ p, 0 < d p)
    (φ : ∀ x, Vec R (d (Q.s x)) →ₗ[R] Vec R (d (Q.t x))) {ι : Type*}
    (F : ι → FreeAlgebra R X) (pos : ι → V × V)
    (hF : ∀ i, F i ∈ Q.compat R (pos i).1 (pos i).2) (hzero : IsMatrixZeroOn Q d φ F pos)
    {v w : V} {g : FreeAlgebra R X} (hg : g ∈ Q.compat R v w)
    (hgI : g ∈ TwoSidedIdeal.span (Set.range F)) :
    realize Q d φ g v w = 0 := by
  have : ∀ p, NeZero (d p) := fun p => ⟨(hd p).ne'⟩
  -- `Ψ(f_i) = 0` by Equation (2), so `Ψ` vanishes on the ideal `(f_1, …, f_r)`
  have hker : TwoSidedIdeal.span (Set.range F) ≤ TwoSidedIdeal.ker (polyRep Q d φ) := by
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, polyRep_apply Q d φ (hF i), hzero i,
      polyAct_zero, LinearMap.zero_comp, LinearMap.comp_zero]
  have h0 : polyRep Q d φ g = 0 := (TwoSidedIdeal.mem_ker _).1 (hker hgI)
  -- by Equation (2), the map `W^{d_v} → W^{d_w}` defined by `φ_{v,w}(g)` is zero
  rw [polyRep_apply Q d φ hg] at h0
  rw [← polyAct_eq_zero_iff]
  apply LinearMap.ext
  intro ω
  have h1 := LinearMap.congr_fun h0 (thetaEquiv R (d v) ω)
  simpa using h1

/-- **Theorem 32 (1)**: if there is a `Q`-matrix certificate of non-membership for `f` and
`(F)`, then `f ∉ (F)`. -/
theorem soundness_certificate (Q : XQuiver X V) (d : V → ℕ)
    (φ : ∀ x, Vec R (d (Q.s x)) →ₗ[R] Vec R (d (Q.t x))) {ι : Type*}
    (F : ι → FreeAlgebra R X) (pos : ι → V × V)
    (hF : ∀ i, F i ∈ Q.compat R (pos i).1 (pos i).2) {f : FreeAlgebra R X} {v w : V}
    (hf : f ∈ Q.compat R v w) (hcert : IsQCertificate Q d φ F pos f v w) :
    f ∉ TwoSidedIdeal.span (Set.range F) := fun h =>
  hcert.2.2 (soundness Q d hcert.1 φ F pos hF hcert.2.1 hf h)

/-- **Theorem 32 (2)**: if `R` is nontrivial and the generators have a matrix zero on `Q`, then
the ideal `(F)` is proper. -/
theorem soundness_proper [Nontrivial R] (Q : XQuiver X V) (d : V → ℕ) (hd : ∀ p, 0 < d p)
    (φ : ∀ x, Vec R (d (Q.s x)) →ₗ[R] Vec R (d (Q.t x))) {ι : Type*}
    (F : ι → FreeAlgebra R X) (pos : ι → V × V)
    (hF : ∀ i, F i ∈ Q.compat R (pos i).1 (pos i).2) (hzero : IsMatrixZeroOn Q d φ F pos)
    (v : V) : (1 : FreeAlgebra R X) ∉ TwoSidedIdeal.span (Set.range F) := by
  intro h
  have h1 := soundness Q d hd φ F pos hF hzero (one_mem_compat Q v) h
  rw [realize_one] at h1
  have : Nonempty (Fin (d v)) := ⟨⟨0, hd v⟩⟩
  obtain ⟨m, hm⟩ := exists_ne (0 : Vec R (d v))
  exact hm (by simpa using LinearMap.congr_fun h1 m)

end MatrixCertificates
