import MatrixCertificates.Basics
import MatrixCertificates.ModuleFinite

/-!
# Matrix certifiable ideals: Proposition 19, Corollary 20, Proposition 22 and Corollary 26

This file formalizes Proposition 19, Corollary 20, Proposition 22 and Corollary 26 of
Section 3.2 for ideals of `K⟨X⟩` over a field `K`. Proposition 19, Corollary 20 and
Proposition 22 are proved outright; Corollary 26 is proved from hypotheses that are not
formalized. Theorem 23 (`thm_pi`) is in `ModuleFinite.lean`, Proposition 25 in `Skew.lean` and
Theorem 27 in `Lie.lean`.

## Main results
* `zeroDim_universal_certificate`: Proposition 19. Proved.
* `matrixCertifiable_of_zeroDim`: Corollary 20. Proved.
* `prop_characterization`: Proposition 22. Proved. `residuallyFiniteDim_of_matrixCertifiable` is
  the direction "matrix certifiable ⇒ residually finite-dimensional"; the other direction is
  `matrixCertifiable_of_residuallyFiniteDim` in `Defs.lean`.
* `cor_galgebra`: Corollary 26, proved from hypotheses that are not formalized here: the two
  hypotheses of Theorem 23 (`AnaninTheorem K` and `EisenbudHochsterFormula (AlgebraicClosure K) n`
  for all `n`) and the Noetherian property of the quotient algebra.

## Auxiliary lemmas
* `Certifiable.regRep`, `Certifiable.regRep_injective`: the left regular representation of a
  finite-dimensional quotient `K⟨X⟩/(F)` and its injectivity. It gives the matrix zero of
  Proposition 19 and is used at the end of the proof of Theorem 35 (`Paths.lean`).
* `isMatrixZero_iff_exists_hom`, `evalMat_eq_hom`: the matrix zeros `A` of `F` correspond to the
  homomorphisms `ρ : K⟨X⟩/(F) → M_d(K)`, and then `f(A) = ρ(f̄)`. Used in the proof of
  Proposition 19; the paper notes this correspondence in Section 3.2, before Definition 21.
* `isPI_of_surjective`, `Certifiable.quotQuot_surjective`, `Certifiable.isNoetherianRing_quot`,
  `Certifiable.isNoetherianRing_quot_op`: steps of the proof of Corollary 26. Quotients of
  PI-algebras are PI-algebras, the map `quotQuot` (`Basics.lean`) from `K⟨X⟩/(F)` onto
  `K⟨X⟩/(G)` for `F ⊆ (G)` is surjective, and `K⟨X⟩/(G)` is left (right) Noetherian if
  `K⟨X⟩/(F)` is.

## Notes on the formalization
* Ideals are given by arbitrary generating sets `F` (not necessarily finite), and `X` is an
  arbitrary type unless `[Finite X]` is assumed. The quotient `K⟨X⟩/(F)` is `Quot F`.
  Zero-dimensional means `Module.Finite K (Quot F)`.
* Proposition 19: the matrix zero is the left regular representation `regRep` of `K⟨X⟩/(F)`;
  its size `d` is positive since the ideal is proper. Corollary 20 follows from it: if
  `f ∉ (F)`, then the ideal is proper, and the matrix zero of Proposition 19 is a matrix
  certificate for `f`.
* `cor_galgebra` (Corollary 26) does not assume that `K⟨X⟩/(F)` is a `G`-algebra, nor that the
  generators have the form of Equation (1). The `G`-algebra property enters the paper's proof only
  through the theorem of Levandovskyy (2005), Theorem 4.7, that `G`-algebras are left and right
  Noetherian; this theorem is not formalized, and the Lean statement instead assumes that
  `K⟨X⟩/(F)` is left or right Noetherian (hypothesis `hNoeth`). Theorem 23 is used in the form
  `thm_pi` (`ModuleFinite.lean`), whose two hypotheses are hypotheses of `cor_galgebra` as
  well: Anan'in's theorem (`hAn`) and the formula of Eisenbud and Hochster (`hEH`), neither of
  which is formalized. So `cor_galgebra` holds for all generating sets `F` with a left or right
  Noetherian PI quotient, under these hypotheses. Since `thm_pi` is stated for arbitrary
  generating sets, the proof does not need the first step of the paper's proof (that the larger
  ideal is finitely generated).
-/

namespace MatrixCertificates

open FreeAlgebra

universe u v

namespace Certifiable

variable {K : Type u} [Field K] {X : Type v}

/-- The left regular representation of a finite-dimensional quotient `K⟨X⟩/(F)`. -/
noncomputable def regRep (F : Set (FreeAlgebra K X)) [Module.Finite K (Quot F)] :
    Quot F →ₐ[K] Matrix (Fin (Module.finrank K (Quot F))) (Fin (Module.finrank K (Quot F))) K :=
  (LinearMap.toMatrixAlgEquiv (Module.finBasis K (Quot F))).toAlgHom.comp
    (Algebra.lmul K (Quot F))

theorem regRep_injective (F : Set (FreeAlgebra K X)) [Module.Finite K (Quot F)] :
    Function.Injective (regRep F) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : Algebra.lmul K (Quot F) a = 0 := by
    apply (LinearMap.toMatrixAlgEquiv (Module.finBasis K (Quot F))).injective
    simpa [regRep] using ha
  simpa using LinearMap.congr_fun h1 1

end Certifiable

open Certifiable

section
variable {K : Type u} [Field K] {X : Type v}

/-- The matrix zeros `A` of `F` correspond to the homomorphisms `ρ : K⟨X⟩/(F) → M_d(K)` with
`ρ(x̄) = A_x` for all `x`. Used in the proof of Proposition 19; the paper notes this
correspondence in Section 3.2, before Definition 21. -/
theorem isMatrixZero_iff_exists_hom (F : Set (FreeAlgebra K X)) {d : ℕ}
    (A : X → Matrix (Fin d) (Fin d) K) :
    IsMatrixZero F A ↔ ∃ ρ : Quot F →ₐ[K] Matrix (Fin d) (Fin d) K,
      ∀ x, ρ (quotMap F (ι K x)) = A x := by
  constructor
  · intro hA
    exact ⟨quotLift F (evalMat A) hA, fun x => by simp [evalMat]⟩
  · rintro ⟨ρ, hρ⟩ g hg
    have hcomp : evalMat A = ρ.comp (quotMap F) := by
      apply FreeAlgebra.hom_ext
      funext x
      simp [evalMat, hρ]
    rw [hcomp, AlgHom.comp_apply,
      (quotMap_eq_zero_iff F g).2 (TwoSidedIdeal.subset_span hg), map_zero]

/-- If `ρ : K⟨X⟩/(F) → M_d(K)` corresponds to `A` as in `isMatrixZero_iff_exists_hom`, then
`f(A) = ρ(f̄)`. Used in the proof of Proposition 19. -/
theorem evalMat_eq_hom (F : Set (FreeAlgebra K X)) {d : ℕ} (A : X → Matrix (Fin d) (Fin d) K)
    (ρ : Quot F →ₐ[K] Matrix (Fin d) (Fin d) K) (hρ : ∀ x, ρ (quotMap F (ι K x)) = A x)
    (f : FreeAlgebra K X) : evalMat A f = ρ (quotMap F f) := by
  have hcomp : evalMat A = ρ.comp (quotMap F) := by
    apply FreeAlgebra.hom_ext
    funext x
    simp [evalMat, hρ]
  rw [hcomp, AlgHom.comp_apply]

/-- **Proposition 19.** A proper zero-dimensional ideal has a matrix zero `A` (of size `d ≥ 1`)
with `f(A) ≠ 0` for all `f ∉ I`, namely the left regular representation of `K⟨X⟩/I`. -/
theorem zeroDim_universal_certificate (F : Set (FreeAlgebra K X)) [Module.Finite K (Quot F)]
    (hproper : (1 : FreeAlgebra K X) ∉ TwoSidedIdeal.span F) :
    ∃ (d : ℕ) (A : X → Matrix (Fin d) (Fin d) K), 0 < d ∧ IsMatrixZero F A ∧
      ∀ f : FreeAlgebra K X, f ∉ TwoSidedIdeal.span F → evalMat A f ≠ 0 := by
  have hne : quotMap F 1 ≠ 0 := fun h => hproper ((quotMap_eq_zero_iff F 1).1 h)
  have : Nontrivial (Quot F) := ⟨⟨_, _, hne⟩⟩
  let A : X → Matrix _ _ K := fun x => regRep F (quotMap F (ι K x))
  refine ⟨_, A, Module.finrank_pos, (isMatrixZero_iff_exists_hom F A).2 ⟨regRep F, fun _ => rfl⟩,
    fun f hf => ?_⟩
  rw [evalMat_eq_hom F A (regRep F) (fun _ => rfl)]
  intro h
  apply hf
  rw [← quotMap_eq_zero_iff]
  exact regRep_injective F (h.trans (map_zero _).symm)

/-- **Corollary 20.** Zero-dimensional ideals are matrix certifiable: if `f ∉ I`, then `I` is
proper, and the matrix zero of Proposition 19 is a matrix certificate for `f`. -/
theorem matrixCertifiable_of_zeroDim (F : Set (FreeAlgebra K X)) [Module.Finite K (Quot F)] :
    MatrixCertifiable F := by
  intro f
  refine ⟨fun hZ => ?_, zeroSetSubset_of_mem⟩
  by_contra hf
  -- the ideal is proper, since it does not contain `f = f * 1`
  have hproper : (1 : FreeAlgebra K X) ∉ TwoSidedIdeal.span F := fun h1 =>
    hf (by simpa using (TwoSidedIdeal.span F).mul_mem_left f 1 h1)
  obtain ⟨d, A, hd, hA, hcert⟩ := zeroDim_universal_certificate F hproper
  exact hcert f hf (hZ d hd A hA)

/-- **Proposition 22**, direction "⇒": if `(F)` is matrix certifiable, then `K⟨X⟩/(F)` is
residually finite-dimensional. -/
theorem residuallyFiniteDim_of_matrixCertifiable (F : Set (FreeAlgebra K X))
    (h : MatrixCertifiable F) : ResiduallyFiniteDim K (Quot F) := by
  intro b hb
  obtain ⟨f, rfl⟩ := quotMap_surjective F b
  have hf : f ∉ TwoSidedIdeal.span F := fun h' => hb ((quotMap_eq_zero_iff F f).2 h')
  rw [← h f] at hf
  simp only [ZeroSetSubset, not_forall] at hf
  obtain ⟨d, _, A, hA, hfA⟩ := hf
  exact ⟨d, quotLift F (evalMat A) hA, hfA⟩

/-- **Proposition 22.** The ideal `(F)` is matrix certifiable over `K` if and only if
`K⟨X⟩/(F)` is residually finite-dimensional over `K`. -/
theorem prop_characterization (F : Set (FreeAlgebra K X)) :
    MatrixCertifiable F ↔ ResiduallyFiniteDim K (Quot F) :=
  ⟨residuallyFiniteDim_of_matrixCertifiable F, matrixCertifiable_of_residuallyFiniteDim F⟩

end

/-! ## PI-algebras and `G`-algebras (Corollary 26) -/

/-- **Proof of Corollary 26.** Quotients (surjective images) of PI-algebras are PI-algebras. -/
theorem isPI_of_surjective {K : Type u} [Field K] {A B : Type*} [Ring A] [Algebra K A] [Ring B]
    [Algebra K B] (φ : A →ₐ[K] B) (hφ : Function.Surjective φ) (h : IsPI K A) : IsPI K B := by
  obtain ⟨m, p, hp, hA⟩ := h
  refine ⟨m, p, hp, fun b => ?_⟩
  choose a ha using fun i => hφ (b i)
  have hcomp : FreeAlgebra.lift K b = φ.comp (FreeAlgebra.lift K a) := by
    apply FreeAlgebra.hom_ext
    funext i
    simp [ha]
  rw [hcomp, AlgHom.comp_apply, hA a, map_zero]

namespace Certifiable

theorem quotQuot_surjective {K : Type u} [Field K] {X : Type v} (F G : Set (FreeAlgebra K X))
    (h : F ⊆ TwoSidedIdeal.span G) : Function.Surjective (quotQuot F G h) := by
  intro y
  obtain ⟨g, rfl⟩ := quotMap_surjective G y
  exact ⟨quotMap F g, rfl⟩

/-- Quotients of left Noetherian rings are left Noetherian (also for noncommutative rings). -/
theorem isNoetherianRing_quot {K : Type u} [Field K] {X : Type v} (F G : Set (FreeAlgebra K X))
    (h : F ⊆ TwoSidedIdeal.span G) (hN : IsNoetherianRing (Quot F)) :
    IsNoetherianRing (Quot G) :=
  isNoetherianRing_of_surjective (Quot F) (Quot G) (quotQuot F G h).toRingHom
    (quotQuot_surjective F G h)

/-- Quotients of right Noetherian rings are right Noetherian. -/
theorem isNoetherianRing_quot_op {K : Type u} [Field K] {X : Type v}
    (F G : Set (FreeAlgebra K X)) (h : F ⊆ TwoSidedIdeal.span G)
    (hN : IsNoetherianRing (Quot F)ᵐᵒᵖ) : IsNoetherianRing (Quot G)ᵐᵒᵖ := by
  refine isNoetherianRing_of_surjective (Quot F)ᵐᵒᵖ (Quot G)ᵐᵒᵖ
    (RingHom.op (quotQuot F G h).toRingHom) ?_
  intro y
  obtain ⟨x, hx⟩ := quotQuot_surjective F G h (MulOpposite.unop y)
  exact ⟨MulOpposite.op x, by simp [hx]⟩

end Certifiable

/-- **Corollary 26**, proved from hypotheses that are NOT proved here: the two hypotheses of
Theorem 23 (`hAn : AnaninTheorem K`, Anan'in (1992), and `hEH`, the formula of Eisenbud and
Hochster (1979), both used through `thm_pi`) and the Noetherian property of the quotient
(`hNoeth`). If `K⟨X⟩/(F)` is a left or right Noetherian PI-algebra, then every ideal
`(G) ⊇ (F)` is matrix certifiable.

In the paper, `K⟨X⟩/(F)` is a `G`-algebra; this enters the proof only through the theorem of
Levandovskyy (2005), Theorem 4.7, that `G`-algebras are left and right Noetherian, which is not
formalized. The Lean statement therefore does not mention `G`-algebras and assumes instead that
`K⟨X⟩/(F)` is left or right Noetherian. The proof does not need the first step of the paper's
proof, that `(G)` is finitely generated, since `thm_pi` is stated for arbitrary generating
sets. -/
theorem cor_galgebra {K : Type u} {X : Type v} [Field K] [Finite X]
    (hAn : AnaninTheorem.{u, v} K) (hEH : ∀ n, EisenbudHochsterFormula (AlgebraicClosure K) n)
    (F : Set (FreeAlgebra K X))
    (hNoeth : IsNoetherianRing (Quot F) ∨ IsNoetherianRing (Quot F)ᵐᵒᵖ) (hPI : IsPI K (Quot F))
    (G : Set (FreeAlgebra K X)) (hFG : F ⊆ TwoSidedIdeal.span G) : MatrixCertifiable G := by
  refine thm_pi hAn hEH G ?_ (isPI_of_surjective (quotQuot F G hFG)
    (Certifiable.quotQuot_surjective F G hFG) hPI)
  rcases hNoeth with h | h
  · exact Or.inl (Certifiable.isNoetherianRing_quot F G hFG h)
  · exact Or.inr (Certifiable.isNoetherianRing_quot_op F G hFG h)

open Certifiable

end MatrixCertificates
