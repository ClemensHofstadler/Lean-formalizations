import MatrixCertificates.Basics

/-!
# The most general quiver: Lemma 37 and Corollary 39

This file contains the definitions of Section 4.3 of the paper that the uniqueness of the most
general quiver rests on: isomorphisms and quotients of quivers, the preorder "more general"
(Definition 36), non-degenerate quivers and most general quivers (Definition 38). It proves
Lemma 37 and Corollary 39 (a most general quiver is unique up to isomorphism). Everything is
proved outright; no result from the literature enters as a hypothesis.

## Main definitions

* `XQuiver.Iso`: isomorphism of quivers `Q ≃ Q'` (Section 4.3, before Definition 36).
* `XQuiver.quot`: the quotient quiver `Q/∼` (Section 4.3, before Definition 36).
* `XQuiver.MoreGeneral`: `Q ⪰ Q'` (Definition 36).
* `XQuiver.NonDegenerate`: non-degenerate quivers (Section 4.3, before Definition 38).
* `XQuiver.Compatible`: `f` is compatible with `Q` (Section 4.1).
* `IsMostGeneral`: most general quiver for a set `F` (Definition 38).

## Main results

* `lem_mgq`: Lemma 37. Proved.
* `mostGeneral_unique`: Corollary 39. Proved.

## Auxiliary lemmas

They are in the namespace `MatrixCertificates.MostGeneral`.
* `iso_symm`, `moreGeneral_of_surjective`: isomorphisms of quivers can be inverted, and a
  surjective vertex map that is compatible with a bijection of the edges exhibits a quotient;
  used in the proof of Lemma 37.
* `finite_of_nonDegenerate`: a non-degenerate quiver with finitely many edges has finitely many
  vertices; used in the proof of Corollary 39.

## Notes on the formalization

* A quiver with edge set `E` is an `XQuiver E V` (source and target maps `E → V`, defined in
  `Defs.lean`). As in the paper, `XQuiver.Iso` and `XQuiver.MoreGeneral` allow a renaming `β`
  of the edges.
* The set `X` of indeterminates is an arbitrary type, not necessarily finite, and `F` is an
  arbitrary set of polynomials, not necessarily finite. Finiteness of `X` is assumed only where
  it is needed (`mostGeneral_unique`).
* In `IsMostGeneral`, the quivers `Q'` of condition 2 range over quivers with edge set `X` and a
  vertex type in the universe of the vertex type of `Q`.
* Lemma 37 follows the proof of the paper. The equivalence relation `∼` obtained there by
  composing the two quotients is the kernel of the composition `V → V' → V` of their vertex
  maps. This composition is surjective, hence injective since `V` is finite, which says that
  `∼` is the identity relation; then the first vertex map `V → V'` is injective, that is, `∼₁`
  is the identity relation.
* Corollary 39 is derived from Lemma 37 as in the paper, with `finite_of_nonDegenerate` for the
  finiteness of the vertex sets.
-/

namespace MatrixCertificates

open FreeAlgebra Relation

universe u v w

/-! ## Definitions -/

/-- **Section 4.3, before Definition 36.** Isomorphism of quivers `Q ≃ Q'`: bijections
`α` on the vertices and `β` on the edges with `α ∘ s = s' ∘ β` and `α ∘ t = t' ∘ β`. -/
def XQuiver.Iso {E : Type*} {V : Type*} {E' : Type*} {V' : Type*} (Q : XQuiver E V)
    (Q' : XQuiver E' V') : Prop :=
  ∃ (α : V ≃ V') (β : E ≃ E'), ∀ e, α (Q.s e) = Q'.s (β e) ∧ α (Q.t e) = Q'.t (β e)

/-- **Section 4.3, before Definition 36.** The quotient quiver `Q/∼` for an equivalence
relation `∼` on the vertices: same edges, source `[s(e)]` and target `[t(e)]`. -/
def XQuiver.quot {E : Type*} {V : Type*} (Q : XQuiver E V) (r : Setoid V) :
    XQuiver E (Quotient r) where
  s e := Quotient.mk r (Q.s e)
  t e := Quotient.mk r (Q.t e)

/-- **Definition 36.** `Q` is more general than `Q'`, `Q ⪰ Q'`: `Q'` is isomorphic to a
quotient quiver of `Q`. -/
def XQuiver.MoreGeneral {E : Type*} {V : Type*} {E' : Type*} {V' : Type*} (Q : XQuiver E V)
    (Q' : XQuiver E' V') : Prop :=
  ∃ r : Setoid V, (Q.quot r).Iso Q'

/-- **Section 4.3, before Definition 38.** `Q` is non-degenerate: every vertex is the source
or the target of an edge. -/
def XQuiver.NonDegenerate {E : Type*} {V : Type*} (Q : XQuiver E V) : Prop :=
  ∀ p : V, ∃ e, Q.s e = p ∨ Q.t e = p

/-- **Section 4.1.** `f` is compatible with `Q`: `f ∈ R⟨X⟩_{p,q}` for some vertices `p, q`. -/
def XQuiver.Compatible {X : Type v} {V : Type w} (R : Type u) [CommRing R] (Q : XQuiver X V)
    (f : FreeAlgebra R X) : Prop :=
  ∃ p q, f ∈ Q.compat R p q

/-- **Definition 38.** `Q` is a most general quiver for `F`: `Q` is non-degenerate, all
polynomials in `F` are compatible with `Q` (condition 1), and `Q ⪰ Q'` for every non-degenerate
quiver `Q'` with edge set `X` that satisfies condition 1 (condition 2). The quivers `Q'` in
condition 2 range over the quivers with a vertex type in the universe of `V`. -/
def IsMostGeneral {X : Type v} {V : Type w} (R : Type u) [CommRing R]
    (F : Set (FreeAlgebra R X)) (Q : XQuiver X V) : Prop :=
  Q.NonDegenerate ∧ (∀ f ∈ F, Q.Compatible R f) ∧
    ∀ (V' : Type w) (Q' : XQuiver X V'), Q'.NonDegenerate → (∀ f ∈ F, Q'.Compatible R f) →
      Q.MoreGeneral Q'

/-! ## Lemma 37 and Corollary 39 -/

namespace MostGeneral

theorem iso_symm {E V E' V' : Type*} {Q : XQuiver E V} {Q' : XQuiver E' V'} (h : Q.Iso Q') :
    Q'.Iso Q := by
  obtain ⟨α, β, h⟩ := h
  refine ⟨α.symm, β.symm, fun e => ?_⟩
  obtain ⟨h1, h2⟩ := h (β.symm e)
  rw [Equiv.apply_symm_apply] at h1 h2
  constructor
  · rw [← h1, Equiv.symm_apply_apply]
  · rw [← h2, Equiv.symm_apply_apply]

/-- A surjective vertex map compatible with an edge bijection exhibits `Q'` as a quotient of `Q`
(namely by the kernel of the vertex map). -/
theorem moreGeneral_of_surjective {E V E' V' : Type*} (Q : XQuiver E V) (Q' : XQuiver E' V')
    (α : V → V') (hα : Function.Surjective α) (β : E ≃ E')
    (h : ∀ e, α (Q.s e) = Q'.s (β e) ∧ α (Q.t e) = Q'.t (β e)) : Q.MoreGeneral Q' :=
  ⟨Setoid.ker α, Setoid.quotientKerEquivOfSurjective α hα, β, fun e => h e⟩

/-- A non-degenerate quiver with finitely many edges has finitely many vertices. -/
theorem finite_of_nonDegenerate {E V : Type*} [Finite E] (Q : XQuiver E V)
    (h : Q.NonDegenerate) : Finite V := by
  have hs : Function.Surjective (Sum.elim Q.s Q.t : E ⊕ E → V) := fun p => by
    obtain ⟨e, he | he⟩ := h p
    exacts [⟨Sum.inl e, he⟩, ⟨Sum.inr e, he⟩]
  exact Finite.of_surjective _ hs

end MostGeneral

open MostGeneral

/-- **Lemma 37.** For quivers with finite vertex sets, `Q ⪰ Q'` and `Q' ⪰ Q` if and only if
`Q ≃ Q'`. As in the paper, the two quotients are composed: the composition `V → V' → V` of
their vertex maps is surjective, hence injective since `V` is finite, so the equivalence
relations are identity relations. -/
theorem lem_mgq {E : Type*} {V : Type*} {E' : Type*} {V' : Type*} [Finite V] [Finite V']
    (Q : XQuiver E V) (Q' : XQuiver E' V') :
    (Q.MoreGeneral Q' ∧ Q'.MoreGeneral Q) ↔ Q.Iso Q' := by
  constructor
  · rintro ⟨⟨r, α, β, h⟩, ⟨r', α', -, -⟩⟩
    -- the vertex maps `V → V/∼₁ ≃ V'` and `V' → V'/∼₂ ≃ V` of the two quotients
    let f : V → V' := fun p => α (Quotient.mk r p)
    let g : V' → V := fun p => α' (Quotient.mk r' p)
    have hf : Function.Surjective f := α.surjective.comp Quotient.mk_surjective
    have hg : Function.Surjective g := α'.surjective.comp Quotient.mk_surjective
    -- composing the quotients: `g ∘ f` is the vertex map of `Q → Q/∼`; it is surjective, so it
    -- is injective since `V` is finite, that is, `∼` is the identity relation
    have hgf : Function.Injective (g ∘ f) := Finite.injective_iff_surjective.2 (hg.comp hf)
    -- hence `∼₁` is the identity relation, that is, `f` is injective
    exact ⟨Equiv.ofBijective f ⟨hgf.of_comp, hf⟩, β, fun e => h e⟩
  · intro h
    obtain ⟨α, β, hαβ⟩ := h
    obtain ⟨α', β', hαβ'⟩ := iso_symm ⟨α, β, hαβ⟩
    exact ⟨moreGeneral_of_surjective Q Q' α α.surjective β hαβ,
      moreGeneral_of_surjective Q' Q α' α'.surjective β' hαβ'⟩

/-- **Corollary 39.** A most general quiver for `F` is unique up to isomorphism (for a finite
set `X` of indeterminates). -/
theorem mostGeneral_unique {X : Type v} [Finite X] {V V' : Type w} (R : Type u) [CommRing R]
    (F : Set (FreeAlgebra R X)) (Q : XQuiver X V) (Q' : XQuiver X V')
    (h : IsMostGeneral R F Q) (h' : IsMostGeneral R F Q') : Q.Iso Q' := by
  have := finite_of_nonDegenerate Q h.1
  have := finite_of_nonDegenerate Q' h'.1
  exact (lem_mgq Q Q').1 ⟨h.2.2 V' Q' h'.1 h'.2.1, h'.2.2 V Q h.1 h.2.1⟩

end MatrixCertificates
