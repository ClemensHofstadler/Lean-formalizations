import MatrixCertificates.Defs

/-!
# Realizations of compatible polynomials (Section 4.1)

This file shows that `realize` (defined in `Defs.lean`) is the realization of Section 4.1 of the
paper on compatible polynomials. It contains no numbered result of the paper; its lemmas are
used in the proofs of Proposition 18, Theorem 32 (`Soundness.lean`), Corollary 34, Theorem 35
and Theorem 42.

## Auxiliary lemmas
* `monomial_nil`, `monomial_cons`, `monomial_append`: monomials of words, used in the proofs of
  Proposition 18, Theorem 32, Corollary 34, Theorem 35 and Theorem 42.
* `mem_compat_of_isPath`, `one_mem_compat`: labels of paths, in particular `1`, are compatible
  polynomials; used in the proofs of Theorem 32 and Corollary 34.
* `blockRep_ι`, `realize_apply`, `realize_add`, `realize_smul`, `realize_zero`: basic properties
  of `blockRep` and `realize`, used in this file and in the proofs of Theorem 32, Corollary 34
  and Theorem 42.
* `realize_one`, `realize_ι`, `blockRep_single`, `realize_mul`: on compatible polynomials,
  `realize` is the realization of the paper: the empty path at `v` is realized by the identity,
  the edge `x` by `φ x`, and products of compatible polynomials by compositions. The key fact is
  the support lemma `blockRep_single`: `b ∈ R⟨X⟩_{u,v}` maps the `u`-component of
  `∏_p R^{d p}` into the `v`-component. These lemmas are used in the proofs of Theorem 32,
  Corollary 34 and Theorem 42.
-/

namespace MatrixCertificates

open FreeAlgebra

universe u v w

variable {R : Type u} [CommRing R] {X : Type v} {V : Type w}

/-! ### Paths, monomials and compatible polynomials -/

theorem monomial_nil : monomial R ([] : List X) = 1 := by
  simp [monomial]

theorem monomial_cons (x : X) (l : List X) : monomial R (x :: l) = ι R x * monomial R l := by
  simp [monomial]

theorem monomial_append (l₁ l₂ : List X) :
    monomial R (l₁ ++ l₂) = monomial R l₁ * monomial R l₂ := by
  simp [monomial]

theorem mem_compat_of_isPath {Q : XQuiver X V} {l : List X} {p q : V} (h : Q.IsPath l p q) :
    monomial R l ∈ Q.compat R p q :=
  Submodule.subset_span ⟨l, h, rfl⟩

theorem one_mem_compat (Q : XQuiver X V) (p : V) : (1 : FreeAlgebra R X) ∈ Q.compat R p p := by
  have h := mem_compat_of_isPath (R := R) (Q := Q) (l := []) (p := p) (q := p) rfl
  rwa [monomial_nil] at h

variable [DecidableEq V]

/-! ### Basic properties of `blockRep` and `realize` -/

section Realize

variable (Q : XQuiver X V) (d : V → ℕ) (φ : ∀ x, Vec R (d (Q.s x)) →ₗ[R] Vec R (d (Q.t x)))

theorem blockRep_ι (x : X) :
    blockRep Q d φ (ι R x) =
      LinearMap.single R (fun p => Vec R (d p)) (Q.t x) ∘ₗ φ x ∘ₗ LinearMap.proj (Q.s x) := by
  simp [blockRep]

theorem realize_apply (g : FreeAlgebra R X) (p q : V) (m : Vec R (d p)) :
    realize Q d φ g p q m = blockRep Q d φ g (Pi.single p m) q := rfl

theorem realize_add (a b : FreeAlgebra R X) (p q : V) :
    realize Q d φ (a + b) p q = realize Q d φ a p q + realize Q d φ b p q := by
  simp [realize, LinearMap.add_comp, LinearMap.comp_add]

theorem realize_smul (c : R) (a : FreeAlgebra R X) (p q : V) :
    realize Q d φ (c • a) p q = c • realize Q d φ a p q := by
  simp [realize, LinearMap.smul_comp, LinearMap.comp_smul]

theorem realize_zero (p q : V) : realize Q d φ 0 p q = 0 := by
  simp [realize]

end Realize

/-! ### `realize` is the realization of the paper on compatible polynomials -/

theorem realize_one (Q : XQuiver X V) (d : V → ℕ)
    (φ : ∀ x, Vec R (d (Q.s x)) →ₗ[R] Vec R (d (Q.t x))) (v : V) :
    realize Q d φ 1 v v = LinearMap.id := by
  apply LinearMap.ext
  intro m
  simp [realize]

theorem realize_ι (Q : XQuiver X V) (d : V → ℕ)
    (φ : ∀ x, Vec R (d (Q.s x)) →ₗ[R] Vec R (d (Q.t x))) (x : X) :
    realize Q d φ (ι R x) (Q.s x) (Q.t x) = φ x := by
  apply LinearMap.ext
  intro m
  simp [realize, blockRep_ι]

/-- Support lemma: a polynomial `b ∈ R⟨X⟩_{u,v}` maps the `u`-component of `∏_p R^{d p}` into the
`v`-component, by its realization. -/
theorem blockRep_single (Q : XQuiver X V) (d : V → ℕ)
    (φ : ∀ x, Vec R (d (Q.s x)) →ₗ[R] Vec R (d (Q.t x))) {b : FreeAlgebra R X} {u v : V}
    (hb : b ∈ Q.compat R u v) (m : Vec R (d u)) :
    blockRep Q d φ b (Pi.single u m) = Pi.single v (realize Q d φ b u v m) := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨l, hl, rfl⟩ := hb
    induction l generalizing v with
    | nil =>
      have h : u = v := hl
      subst h
      simp [monomial_nil, realize_one]
    | cons x l ih =>
      obtain ⟨hl, rfl⟩ := hl
      have h1 : blockRep Q d φ (monomial R (x :: l)) (Pi.single u m) =
          Pi.single (Q.t x) (φ x (realize Q d φ (monomial R l) u (Q.s x) m)) := by
        rw [monomial_cons, map_mul, Module.End.mul_apply, ih hl, blockRep_ι]
        simp
      rw [h1, realize_apply Q d φ (monomial R (x :: l)), h1, Pi.single_eq_same]
  | zero => simp [realize_zero]
  | add a b _ _ ha hb => simp [realize_add, ha, hb, Pi.single_add]
  | smul c a _ ha => simp [realize_smul, ha, Pi.single_smul]

theorem realize_mul (Q : XQuiver X V) (d : V → ℕ)
    (φ : ∀ x, Vec R (d (Q.s x)) →ₗ[R] Vec R (d (Q.t x))) {a b : FreeAlgebra R X} {u v w : V}
    (hb : b ∈ Q.compat R u v) :
    realize Q d φ (a * b) u w = realize Q d φ a v w ∘ₗ realize Q d φ b u v := by
  apply LinearMap.ext
  intro m
  rw [LinearMap.comp_apply, realize_apply, realize_apply, map_mul, Module.End.mul_apply,
    blockRep_single Q d φ hb]

end MatrixCertificates
