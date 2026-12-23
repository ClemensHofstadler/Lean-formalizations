import MatrixCertificates.Basics

/-!
# Decidability of membership in matrix certifiable ideals (Proposition 18)

Proposition 18 of the paper states that over a computable ring the membership problem of a
matrix certifiable ideal is decidable. Its proof is the discussion in Section 3.2 before
Proposition 18: membership is confirmed by a brute-force search over cofactor representations,
non-membership by a brute-force search over tuples of square matrices, and running both searches
in parallel decides membership. This file formalizes this argument with the notions of
computability of Mathlib (`prop_decidable`).

## Main definitions
* `IsComputableRing`: a computable ring.
* `PolyCode`, `decodePoly`: codes of noncommutative polynomials (the input of the decision
  problem) and the polynomial of a code.

## Main results
* `prop_decidable`: Proposition 18. Proved.

## Auxiliary lemmas
All of them are steps of the proof of Proposition 18, in the order of the file:
* `decidable_of_matrixCertifiable`: the logical core of the proof. If membership in `(F)` and
  the existence of a matrix certificate are both semi-decidable for a coding
  `toPoly : α → R⟨X⟩` of polynomials, and `(F)` is matrix certifiable, then membership in `(F)`
  is decidable.
* Computable list combinators (`Decidability.list_foldl`, `Decidability.list_map` and others)
  and `Decidability.re_exists`: an existential quantifier in front of a computable Boolean test
  gives a semi-decidable predicate.
* Arithmetic on codes (`Decidability.cneg`, `Decidability.cmul`, the `decodePoly_*` lemmas),
  `decodePoly_surjective` (every polynomial has a code), and the zero test
  `Decidability.isZero` (`Decidability.isZero_iff`).
* Cofactor representations: the test `Decidability.memTest` of a list of triples
  `(p_j, i_j, q_j)`; some list passes it iff the polynomial lies in `(G)`
  (`Decidability.mem_span_iff_exists_memTest`).
* Matrix certificates: the test `Decidability.certTest` of a code of a tuple of matrices; some
  code passes it iff there is a matrix certificate (`Decidability.exists_certTest_iff`).
* Computability of the tests: `Decidability.comp_memTest`, `Decidability.comp_certTest`.

## Notes on the formalization

The paper does not define "computable ring" and "decidable"; the Lean statements use the
following standard notions of Mathlib (`Mathlib.Computability`).
* **Codes.** A type `α` with an instance `Primcodable α` comes with an injective map
  `encode : α → ℕ` and a map `decode : ℕ → Option α` with `decode (encode a) = some a`, such that
  `k ↦ encode (decode k)` is primitive recursive. In particular the set of codes of elements of
  `α` is decidable, and so is equality on `α` (compare codes, `Primrec.eq`). Mathlib provides
  such instances for `ℕ`, `Fin n`, products and lists, built from the instances of the
  components.
* **Computable functions.** `Computable f` for `f : α → β` means that the function on codes
  `encode a ↦ encode (f a)` is partial recursive (Mathlib's `Nat.Partrec`) and total;
  `Computable₂` is the same for functions of two arguments.
* **Decidable and semi-decidable predicates.** For a predicate `p` on a `Primcodable` type,
  `ComputablePred p` means that there is a computable function with values in `Bool` that
  returns `true` exactly on the elements satisfying `p`, i.e. `p` is decidable. `REPred p` means
  that `p` is the domain of a partial recursive function, i.e. `p` is semi-decidable
  (recursively enumerable).
* **Computable ring** (`IsComputableRing`). A commutative ring `R` with an instance
  `Primcodable R` such that `+`, `*` and `-` are computable. This is the usual notion of a
  computable ring: the elements are coded injectively by natural numbers, the set of codes is
  decidable and the ring operations are computable on codes. Equality is not an extra
  assumption: it is decidable by comparing codes. The constants `0` and `1` are computable like
  every constant. The paper notes that a computable ring is recursively enumerable; here the
  enumeration is `decode`.
* **Input.** `X = {x_1, …, x_n}` is `Fin n` (the paper fixes a finite `X` at the beginning of
  Section 2). A polynomial is given by a code `c : PolyCode R n`, a list of terms
  `(coefficient, word)`, and stands for the polynomial `decodePoly c`. Different codes may give
  the same polynomial, so the decided predicate is a predicate on codes; it depends only on the
  polynomial `decodePoly c`, and every polynomial has a code (`decodePoly_surjective`).
* **Fixed generators.** As in "the membership problem of the ideal `(f_1, …, f_r)`"
  (Section 2), the generators are fixed: they are given by a list `G` of codes, which is a
  parameter of the statement and not part of the input. The statement says that for every such
  `G` with `(G)` matrix certifiable over `R` there is an algorithm; it does not claim that the
  algorithm can be computed from `G`.
* **Matrix certifiable.** The hypothesis is `MatrixCertifiable` of `Defs.lean`, i.e.
  Definition 17 with matrix zeros over `R` of all sizes `d ≥ 1`.
* **The two searches** are formalized as `REPred`s of the form "`∃ b, test a b = true`" with a
  computable Boolean test (`re_exists`):
  - membership: `b` is a list of triples `(p_j, i_j, q_j)` of codes and indices (a cofactor
    representation `f = ∑ p_j f_{i_j} q_j`, Section 2), and the test checks that
    `f - ∑ p_j f_{i_j} q_j` has only zero coefficients (`memTest`, correctness
    `mem_span_iff_exists_memTest`);
  - non-membership: `b = (m, M)` codes a tuple of `(m+1) × (m+1)` matrices (entries read
    totally, with default `0`), and the test evaluates all generators and `f` at these matrices,
    applied to all unit vectors, by list arithmetic (`certTest`, correctness
    `exists_certTest_iff`).
* The search over all `b` is the unbounded search `Nat.rfind` over the codes of `b`, and
  "running both searches in parallel" is Post's theorem: a predicate that is semi-decidable and
  whose complement is semi-decidable is decidable
  (`ComputablePred.computable_iff_re_compl_re'`). Matrix certifiability turns "there is a
  matrix certificate" into the complement of membership.
* `Computable` versions of `List.foldl`, `List.foldr`, `List.map`, `List.flatMap`, `List.all`
  and `List.sum` with computable step functions (Mathlib only has the `Primrec` versions) are
  derived from `Computable.nat_rec`.
-/

namespace MatrixCertificates

open FreeAlgebra

/-- The logical core of the proof of Proposition 18 (`prop_decidable`): if membership in `(F)`
is semi-decidable and the existence of a matrix certificate is semi-decidable (for a computable
ring, by the two brute-force searches of the paper), and `(F)` is matrix certifiable, then the
membership problem of `(F)` is decidable. `toPoly` is a coding of polynomials. -/
theorem decidable_of_matrixCertifiable {R : Type*} [CommRing R] {X : Type*} {α : Type*}
    [Primcodable α] (toPoly : α → FreeAlgebra R X) (F : Set (FreeAlgebra R X))
    (h1 : REPred fun a => toPoly a ∈ TwoSidedIdeal.span F)
    (h2 : REPred fun a => ∃ d : ℕ, 0 < d ∧ ∃ A : X → Matrix (Fin d) (Fin d) R,
      IsMatrixCertificate F (toPoly a) A)
    (hF : MatrixCertifiable F) :
    ComputablePred fun a => toPoly a ∈ TwoSidedIdeal.span F := by
  rw [ComputablePred.computable_iff_re_compl_re']
  refine ⟨h1, h2.of_eq fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨d, hd, A, hA, hne⟩ hmem
    exact hne (zeroSetSubset_of_mem hmem d hd A hA)
  · intro hnot
    rw [← hF] at hnot
    simp only [ZeroSetSubset, not_forall] at hnot
    obtain ⟨d, hd, A, hA, hne⟩ := hnot
    exact ⟨d, hd, A, hA, hne⟩

namespace Decidability

open Encodable

variable {α β γ σ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

/-! ### Computable list combinators -/

/-- One step of the left fold, on the pair (remaining list, accumulator). -/
def foldStep (h : σ × β → σ) (p : List β × σ) : List β × σ :=
  match p.1 with
  | [] => p
  | b :: l => (l, h (p.2, b))

omit [Primcodable β] [Primcodable σ] in
theorem foldStep_iterate (h : σ × β → σ) (l : List β) (s : σ) :
    (foldStep h)^[l.length] (l, s) = ([], l.foldl (fun s b => h (s, b)) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih => simp [foldStep, ih]

omit [Primcodable σ] in
theorem rec_eq_iterate (f : σ → σ) (x : σ) (k : ℕ) :
    Nat.rec (motive := fun _ => σ) x (fun _ IH => f IH) k = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ← ih]

/-- Left folds with a computable step function are computable (Mathlib only has the `Primrec`
version `Primrec.list_foldl`). -/
theorem list_foldl {f : α → List β} {g : α → σ} {h : α → σ × β → σ} (hf : Computable f)
    (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldl (fun s b => h a (s, b)) (g a) := by
  have hstep : Computable₂ fun a (p : List β × σ) => foldStep (h a) p := by
    have : Computable₂ fun a (p : List β × σ) =>
        Option.casesOn (motive := fun _ => List β × σ) (p.1.head?) p
          (fun b => (p.1.tail, h a (p.2, b))) :=
      (Computable.option_casesOn (Primrec.list_head?.to_comp.comp (Computable.fst.comp
        Computable.snd)) Computable.snd
        ((Primrec.list_tail.to_comp.comp (Computable.fst.comp (Computable.snd.comp
          Computable.fst))).pair (hh.comp (Computable.fst.comp Computable.fst)
          ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair
            Computable.snd))).to₂).to₂
    refine this.of_eq fun ⟨a, l, s⟩ => ?_
    cases l <;> rfl
  have := Computable.nat_rec (Computable.list_length.comp hf) (hf.pair hg)
    (hstep.comp Computable.fst (Computable.snd.comp Computable.snd)).to₂
  refine (Computable.snd.comp this).of_eq fun a => ?_
  simp only
  rw [rec_eq_iterate (foldStep (h a)) (f a, g a), foldStep_iterate]

omit [Primcodable β] [Primcodable σ] in
theorem foldl_concat (g : β → σ) (l : List β) (s : List σ) :
    l.foldl (fun s b => s ++ [g b]) s = s ++ l.map g := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih => simp [ih]

omit [Primcodable β] [Primcodable σ] in
theorem foldl_append (g : β → List σ) (l : List β) (s : List σ) :
    l.foldl (fun s b => s ++ g b) s = s ++ l.flatMap g := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih => simp [ih]

omit [Primcodable β] in
theorem foldl_and (p : β → Bool) (l : List β) (s : Bool) :
    l.foldl (fun s b => s && p b) s = (s && l.all p) := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih => simp [ih, Bool.and_assoc]

theorem list_map {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) := by
  have := list_foldl (h := fun a (p : List σ × β) => p.1 ++ [g a p.2]) hf
    (Computable.const ([] : List σ))
    (Computable.list_concat.comp (Computable.fst.comp Computable.snd)
      (hg.comp Computable.fst (Computable.snd.comp Computable.snd))).to₂
  refine this.of_eq fun a => ?_
  simp only
  rw [foldl_concat (g a)]
  simp

theorem list_flatMap {f : α → List β} {g : α → β → List σ} (hf : Computable f)
    (hg : Computable₂ g) : Computable fun a => (f a).flatMap (g a) := by
  have := list_foldl (h := fun a (p : List σ × β) => p.1 ++ g a p.2) hf
    (Computable.const ([] : List σ))
    (Computable.list_append.comp (Computable.fst.comp Computable.snd)
      (hg.comp Computable.fst (Computable.snd.comp Computable.snd))).to₂
  refine this.of_eq fun a => ?_
  simp only
  rw [foldl_append (g a)]
  simp

theorem list_all {f : α → List β} {p : α → β → Bool} (hf : Computable f)
    (hp : Computable₂ p) : Computable fun a => (f a).all (p a) := by
  have := list_foldl (h := fun a (q : Bool × β) => q.1 && p a q.2) hf
    (Computable.const true)
    (Primrec.and.to_comp.comp (Computable.fst.comp Computable.snd)
      (hp.comp Computable.fst (Computable.snd.comp Computable.snd))).to₂
  refine this.of_eq fun a => ?_
  simp only
  rw [foldl_and (p a)]
  simp

theorem list_foldr {f : α → List β} {g : α → σ} {h : α → β × σ → σ} (hf : Computable f)
    (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldr (fun b s => h a (b, s)) (g a) := by
  have := list_foldl (h := fun a (p : σ × β) => h a (p.2, p.1))
    (Computable.list_reverse.comp hf) hg
    (hh.comp Computable.fst ((Computable.snd.comp Computable.snd).pair
      (Computable.fst.comp Computable.snd))).to₂
  refine this.of_eq fun a => ?_
  rw [List.foldr_eq_foldl_reverse]

theorem foldl_add {M : Type*} [AddCommMonoid M] (l : List M) (s : M) :
    l.foldl (fun s b => s + b) s = s + l.sum := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih => simp [ih, add_assoc]

theorem list_sum {M : Type*} [AddCommMonoid M] [Primcodable M]
    (hadd : Computable₂ fun a b : M => a + b) {f : α → List M} (hf : Computable f) :
    Computable fun a => (f a).sum := by
  have := list_foldl (h := fun _ (p : M × M) => p.1 + p.2) hf (Computable.const (0 : M))
    (hadd.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)).to₂
  refine this.of_eq fun a => ?_
  simp only
  rw [foldl_add]
  simp

/-- An existential quantifier over a `Primcodable` type in front of a
computable Boolean test gives a recursively enumerable predicate. -/
theorem re_exists {p : α → β → Bool} (hp : Computable₂ p) :
    REPred fun a => ∃ b, p a b = true := by
  have hq : Computable₂ fun a (k : ℕ) =>
      Option.casesOn (motive := fun _ => Bool) (decode (α := β) k) false (p a) :=
    (Computable.option_casesOn (Computable.decode.comp Computable.snd) (Computable.const false)
      (hp.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂).to₂
  have := (Partrec.rfind (hq.partrec₂)).dom_re
  refine this.of_eq fun a => ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨k, hk, -⟩
    simp only [PFun.coe_val, Part.mem_some_iff] at hk
    revert hk
    cases decode (α := β) k with
    | none => simp
    | some b => exact fun hb => ⟨b, hb.symm⟩
  · rintro ⟨b, hb⟩
    refine ⟨encode b, ?_, fun _ => trivial⟩
    simp [PFun.coe_val, encodek, hb]

end Decidability

/-! ## Computable rings and codes of polynomials -/

/-- A computable ring: a commutative ring with a coding by natural numbers such that the ring
operations are computable. -/
structure IsComputableRing (R : Type*) [CommRing R] [Primcodable R] : Prop where
  add : Computable₂ (fun a b : R => a + b)
  mul : Computable₂ (fun a b : R => a * b)
  neg : Computable (fun a : R => -a)

/-- Codes of polynomials in `R⟨x_1, …, x_n⟩`: lists of terms (coefficient, word). -/
abbrev PolyCode (R : Type*) (n : ℕ) : Type _ := List (R × List (Fin n))

/-- The polynomial of a code. -/
noncomputable def decodePoly {R : Type*} [CommRing R] {n : ℕ} (c : PolyCode R n) :
    FreeAlgebra R (Fin n) :=
  (c.map fun t => t.1 • monomial R t.2).sum

namespace Decidability

variable {R : Type*} [CommRing R] {n : ℕ}

@[simp] theorem decodePoly_nil : decodePoly ([] : PolyCode R n) = 0 := by
  simp [decodePoly]

@[simp] theorem decodePoly_cons (t : R × List (Fin n)) (c : PolyCode R n) :
    decodePoly (t :: c) = t.1 • monomial R t.2 + decodePoly c := by
  simp [decodePoly]

@[simp] theorem decodePoly_append (c c' : PolyCode R n) :
    decodePoly (c ++ c') = decodePoly c + decodePoly c' := by
  simp [decodePoly]

/-- The code `[(r, [])]` of a constant. -/
theorem decodePoly_const (r : R) : decodePoly ([(r, [])] : PolyCode R n) = algebraMap R _ r := by
  simp [monomial, Algebra.algebraMap_eq_smul_one]

/-- Negation of codes. -/
def cneg (c : PolyCode R n) : PolyCode R n := c.map fun t => (-t.1, t.2)

@[simp] theorem decodePoly_cneg (c : PolyCode R n) : decodePoly (cneg c) = -decodePoly c := by
  induction c with
  | nil => simp [cneg]
  | cons t c ih =>
    simp only [cneg, List.map_cons, decodePoly_cons, neg_smul, neg_add] at ih ⊢
    rw [ih]

/-- Product of a term and a code. -/
def cmulTerm (t : R × List (Fin n)) (c : PolyCode R n) : PolyCode R n :=
  c.map fun t' => (t.1 * t'.1, t.2 ++ t'.2)

/-- Product of codes. -/
def cmul (c c' : PolyCode R n) : PolyCode R n := c.flatMap fun t => cmulTerm t c'

theorem decodePoly_cmulTerm (t : R × List (Fin n)) (c : PolyCode R n) :
    decodePoly (cmulTerm t c) = (t.1 • monomial R t.2) * decodePoly c := by
  induction c with
  | nil => simp [cmulTerm]
  | cons t' c ih =>
    simp only [cmulTerm, List.map_cons, decodePoly_cons] at ih ⊢
    rw [ih, mul_add, smul_mul_smul_comm, monomial_append]

@[simp] theorem decodePoly_cmul (c c' : PolyCode R n) :
    decodePoly (cmul c c') = decodePoly c * decodePoly c' := by
  induction c with
  | nil => simp [cmul]
  | cons t c ih =>
    simp only [cmul, List.flatMap_cons, decodePoly_append, decodePoly_cons] at ih ⊢
    rw [ih, decodePoly_cmulTerm, add_mul]

end Decidability

open _root_.MatrixCertificates.Decidability in
/-- Every noncommutative polynomial has a code (by induction on the free algebra). -/
theorem decodePoly_surjective {R : Type*} [CommRing R] {n : ℕ} :
    Function.Surjective (decodePoly : PolyCode R n → FreeAlgebra R (Fin n)) := by
  intro f
  induction f using FreeAlgebra.induction with
  | grade0 r => exact ⟨[(r, [])], decodePoly_const r⟩
  | grade1 x => exact ⟨[(1, [x])], by simp [monomial]⟩
  | mul a b ha hb =>
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨c', rfl⟩ := hb
    exact ⟨cmul c c', decodePoly_cmul c c'⟩
  | add a b ha hb =>
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨c', rfl⟩ := hb
    exact ⟨c ++ c', decodePoly_append c c'⟩

namespace Decidability

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The sum of the coefficients of the word `w` in a code. -/
def csum [DecidableEq R] (c : PolyCode R n) (w : List (Fin n)) : R :=
  (c.map fun t => if t.2 = w then t.1 else 0).sum

theorem coeff_decodePoly [DecidableEq R] (c : PolyCode R n) (w : List (Fin n)) :
    coeff w (decodePoly c) = csum c w := by
  induction c with
  | nil => simp [csum]
  | cons t c ih =>
    simp only [csum, decodePoly_cons, map_add, map_smul, coeff_monomial, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs <;> simp

/-- Zero test for codes. -/
def isZero [DecidableEq R] (c : PolyCode R n) : Bool := c.all fun t => decide (csum c t.2 = 0)

theorem isZero_iff [DecidableEq R] (c : PolyCode R n) : isZero c = true ↔ decodePoly c = 0 := by
  constructor
  · intro h
    simp only [isZero, List.all_eq_true, decide_eq_true_eq] at h
    apply ext_coeff
    intro l
    rw [coeff_decodePoly, map_zero]
    by_cases hl : ∃ t ∈ c, t.2 = l
    · obtain ⟨t, ht, rfl⟩ := hl
      exact h t ht
    · push Not at hl
      apply List.sum_eq_zero
      intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨t, ht, rfl⟩ := hr
      simp [hl t ht]
  · intro h
    simp only [isZero, List.all_eq_true, decide_eq_true_eq]
    intro t _
    rw [← coeff_decodePoly, h, map_zero]

/-! ### Cofactor representations -/

/-- The set of generators `{f_1, …, f_r}` given by a list of codes. -/
def genSet (G : List (PolyCode R n)) : Set (FreeAlgebra R (Fin n)) :=
  {g | ∃ c ∈ G, g = decodePoly c}

/-- The `i`-th generator (the zero code if `i` is out of range). -/
def gen (G : List (PolyCode R n)) (i : ℕ) : PolyCode R n := G.getD i []

/-- The expansion `∑ p_j f_{i_j} q_j` of a list of triples `(p_j, i_j, q_j)`. -/
def expand (G : List (PolyCode R n)) (w : List (PolyCode R n × ℕ × PolyCode R n)) :
    PolyCode R n :=
  w.flatMap fun x => cmul (cmul x.1 (gen G x.2.1)) x.2.2

/-- The test whether `w` is a cofactor representation of the polynomial of `c`. -/
def memTest [DecidableEq R] (G : List (PolyCode R n)) (c : PolyCode R n)
    (w : List (PolyCode R n × ℕ × PolyCode R n)) : Bool :=
  isZero (c ++ cneg (expand G w))

theorem decodePoly_gen_mem (G : List (PolyCode R n)) (i : ℕ) :
    decodePoly (gen G i) ∈ TwoSidedIdeal.span (genSet G) := by
  rw [gen, List.getD_eq_getElem?_getD]
  cases h : G[i]? with
  | none => simp
  | some c => exact TwoSidedIdeal.subset_span ⟨c, List.mem_of_getElem? h, rfl⟩

theorem decodePoly_expand_mem (G : List (PolyCode R n))
    (w : List (PolyCode R n × ℕ × PolyCode R n)) :
    decodePoly (expand G w) ∈ TwoSidedIdeal.span (genSet G) := by
  induction w with
  | nil => simp [expand]
  | cons x w ih =>
    simp only [expand, List.flatMap_cons, decodePoly_append, decodePoly_cmul] at ih ⊢
    exact TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (decodePoly_gen_mem G _))) ih

theorem decodePoly_expand_map (G : List (PolyCode R n))
    (w : List (PolyCode R n × ℕ × PolyCode R n)) (a b : PolyCode R n) :
    decodePoly (expand G (w.map fun t => (cmul a t.1, t.2.1, cmul t.2.2 b))) =
      decodePoly a * decodePoly (expand G w) * decodePoly b := by
  induction w with
  | nil => simp [expand]
  | cons x w ih =>
    simp only [expand, List.map_cons, List.flatMap_cons, decodePoly_append,
      decodePoly_cmul] at ih ⊢
    rw [ih]
    noncomm_ring

/-- Cofactor representations: `f ∈ (G)` iff `f` is the expansion `∑ p_j f_{i_j} q_j` of a list
of triples `(p_j, i_j, q_j)`. Through `mem_span_iff_exists_memTest`, it shows that the search
for cofactor representations in the proof of Proposition 18 finds exactly the elements of
`(G)`. -/
theorem mem_span_iff_exists_expand (G : List (PolyCode R n)) (f : FreeAlgebra R (Fin n)) :
    f ∈ TwoSidedIdeal.span (genSet G) ↔ ∃ w, decodePoly (expand G w) = f := by
  constructor
  · intro hf
    let one : PolyCode R n := [(1, [])]
    have hone : decodePoly one = 1 := by simp [one, monomial]
    let S : TwoSidedIdeal (FreeAlgebra R (Fin n)) := TwoSidedIdeal.mk'
      {f | ∃ w, decodePoly (expand G w) = f}
      ⟨[], by simp [expand]⟩
      (by
        rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
        exact ⟨w₁ ++ w₂, by simp [expand]⟩)
      (by
        rintro _ ⟨w, rfl⟩
        refine ⟨w.map fun t => (cmul [(-1, [])] t.1, t.2.1, cmul t.2.2 one), ?_⟩
        rw [decodePoly_expand_map, hone, decodePoly_const]
        simp)
      (by
        rintro x _ ⟨w, rfl⟩
        obtain ⟨cx, rfl⟩ := decodePoly_surjective x
        refine ⟨w.map fun t => (cmul cx t.1, t.2.1, cmul t.2.2 one), ?_⟩
        rw [decodePoly_expand_map, hone, mul_one])
      (by
        rintro _ y ⟨w, rfl⟩
        obtain ⟨cy, rfl⟩ := decodePoly_surjective y
        refine ⟨w.map fun t => (cmul one t.1, t.2.1, cmul t.2.2 cy), ?_⟩
        rw [decodePoly_expand_map, hone, one_mul])
    have hle : TwoSidedIdeal.span (genSet G) ≤ S := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
      refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 ⟨[(one, i, one)], ?_⟩
      simp [expand, gen, List.getD_eq_getElem?_getD, hi, hone]
    have h := hle hf
    simp only [S, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] at h
    exact h
  · rintro ⟨w, rfl⟩
    exact decodePoly_expand_mem G w

theorem mem_span_iff_exists_memTest [DecidableEq R] (G : List (PolyCode R n)) (c : PolyCode R n) :
    decodePoly c ∈ TwoSidedIdeal.span (genSet G) ↔ ∃ w, memTest G c w = true := by
  rw [mem_span_iff_exists_expand]
  simp only [memTest, isZero_iff, decodePoly_append, decodePoly_cneg]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, by rw [hw, add_neg_cancel]⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, (add_neg_eq_zero.1 hw).symm⟩

/-! ### Matrix certificates -/

open Matrix

/-- Data coding a tuple of square matrices: `(m, M)` codes matrices of size `d = m + 1` with
entries `M[x][i][j]` (read totally, with default `0`). -/
abbrev MatData (R : Type*) : Type _ := ℕ × List (List (List R))

/-- The entry `M[x][i][j]` (default `0`). -/
def entry (M : List (List (List R))) (x i j : ℕ) : R := ((M.getD x []).getD i []).getD j 0

/-- The tuple of `d × d` matrices coded by `M`. -/
def matFun' (d : ℕ) (M : List (List (List R))) : Fin n → Matrix (Fin d) (Fin d) R :=
  fun x i j => entry M x i j

/-- The tuple of matrices coded by `D`. -/
def matFun (D : MatData R) : Fin n → Matrix (Fin (D.1 + 1)) (Fin (D.1 + 1)) R :=
  matFun' (D.1 + 1) D.2

/-- The vector in `R^d` coded by a list (default `0`). -/
def vecFun (d : ℕ) (v : List R) : Fin d → R := fun k => v.getD k 0

/-- Matrix-vector product `M[x] · v`. -/
def mv (d : ℕ) (M : List (List (List R))) (x : ℕ) (v : List R) : List R :=
  (List.range d).map fun i => ((List.range d).map fun k => entry M x i k * v.getD k 0).sum

/-- Application of the monomial of a word to a vector. -/
def wordApply (d : ℕ) (M : List (List (List R))) (w : List (Fin n)) (v : List R) : List R :=
  w.foldr (fun (x : Fin n) v => mv d M (x : ℕ) v) v

/-- One step of the application of a polynomial to a vector. -/
def polyStep (d : ℕ) (M : List (List (List R))) (v : List R) (acc : List R)
    (t : R × List (Fin n)) : List R :=
  (List.range d).map fun i => acc.getD i 0 + t.1 * (wordApply d M t.2 v).getD i 0

/-- Application of a polynomial to a vector. -/
def polyApply (d : ℕ) (M : List (List (List R))) (c : PolyCode R n) (v : List R) : List R :=
  c.foldl (polyStep d M v) []

/-- The `j`-th unit vector. -/
def unitVec (d j : ℕ) : List R := (List.range d).map fun i => if i = j then 1 else 0

/-- Zero test for vectors. -/
def vecZero [DecidableEq R] (d : ℕ) (v : List R) : Bool :=
  (List.range d).all fun i => decide (v.getD i 0 = 0)

/-- Zero test for the evaluation of a polynomial at the coded matrices. -/
def matZero [DecidableEq R] (d : ℕ) (M : List (List (List R))) (c : PolyCode R n) : Bool :=
  (List.range d).all fun j => vecZero d (polyApply d M c (unitVec d j))

/-- The test whether `D` codes a matrix certificate for `c` and `(G)`. -/
def certTest [DecidableEq R] (G : List (PolyCode R n)) (c : PolyCode R n) (D : MatData R) :
    Bool :=
  G.all (fun g => matZero (D.1 + 1) D.2 g) && !matZero (D.1 + 1) D.2 c

theorem getD_range_map (d : ℕ) (g : ℕ → R) {i : ℕ} (hi : i < d) :
    ((List.range d).map g).getD i 0 = g i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem sum_range_map (d : ℕ) (g : ℕ → R) :
    ((List.range d).map g).sum = ∑ k : Fin d, g k := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.range_succ, Fin.sum_univ_castSucc, ih]

theorem vecFun_mv (d : ℕ) (M : List (List (List R))) (x : Fin n) (v : List R) :
    vecFun d (mv d M x v) = matFun' d M x *ᵥ vecFun d v := by
  funext i
  simp only [vecFun, mv, getD_range_map d _ i.2, sum_range_map, Matrix.mulVec, dotProduct,
    matFun']

theorem vecFun_wordApply (d : ℕ) (M : List (List (List R))) (w : List (Fin n)) (v : List R) :
    vecFun d (wordApply d M w v) = evalMat (matFun' d M) (monomial R w) *ᵥ vecFun d v := by
  induction w with
  | nil => simp [wordApply, monomial]
  | cons x w ih =>
    simp only [wordApply, List.foldr_cons] at ih ⊢
    rw [vecFun_mv, ih, Matrix.mulVec_mulVec, monomial_cons, map_mul, evalMat_ι]

theorem vecFun_polyStep (d : ℕ) (M : List (List (List R))) (v acc : List R)
    (t : R × List (Fin n)) :
    vecFun d (polyStep d M v acc t) =
      vecFun d acc + t.1 • (evalMat (matFun' d M) (monomial R t.2) *ᵥ vecFun d v) := by
  funext i
  rw [← vecFun_wordApply]
  simp [vecFun, polyStep]

theorem vecFun_foldl (d : ℕ) (M : List (List (List R))) (c : PolyCode R n) (v acc : List R) :
    vecFun d (c.foldl (polyStep d M v) acc) =
      vecFun d acc + evalMat (matFun' d M) (decodePoly c) *ᵥ vecFun d v := by
  induction c generalizing acc with
  | nil => simp
  | cons t c ih =>
    rw [List.foldl_cons, ih, vecFun_polyStep, decodePoly_cons, map_add, map_smul,
      Matrix.add_mulVec, Matrix.smul_mulVec, add_assoc]

theorem vecFun_polyApply (d : ℕ) (M : List (List (List R))) (c : PolyCode R n) (v : List R) :
    vecFun d (polyApply d M c v) = evalMat (matFun' d M) (decodePoly c) *ᵥ vecFun d v := by
  rw [polyApply, vecFun_foldl]
  have : vecFun d ([] : List R) = 0 := by funext i; simp [vecFun]
  rw [this, zero_add]

theorem vecZero_iff [DecidableEq R] (d : ℕ) (v : List R) :
    vecZero d v = true ↔ vecFun d v = 0 := by
  simp only [vecZero, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h
    funext i
    exact h i i.2
  · intro h i hi
    exact congrFun h ⟨i, hi⟩

theorem mulVec_vecFun_unitVec (d : ℕ) (B : Matrix (Fin d) (Fin d) R) (j : Fin d) :
    B *ᵥ vecFun d (unitVec d j) = fun i => B i j := by
  funext i
  simp [Matrix.mulVec, dotProduct, vecFun, unitVec, Fin.val_inj]

theorem matZero_iff [DecidableEq R] (d : ℕ) (M : List (List (List R))) (c : PolyCode R n) :
    matZero d M c = true ↔ evalMat (matFun' d M) (decodePoly c) = 0 := by
  simp only [matZero, List.all_eq_true, List.mem_range, vecZero_iff, vecFun_polyApply]
  constructor
  · intro h
    ext i j
    have := congrFun (h j j.2) i
    rw [mulVec_vecFun_unitVec] at this
    simpa using this
  · intro h j hj
    rw [show j = ((⟨j, hj⟩ : Fin d) : ℕ) from rfl, mulVec_vecFun_unitVec, h]
    rfl

theorem certTest_iff [DecidableEq R] (G : List (PolyCode R n)) (c : PolyCode R n)
    (D : MatData R) :
    certTest G c D = true ↔ IsMatrixCertificate (genSet G) (decodePoly c) (matFun D) := by
  simp only [certTest, Bool.and_eq_true, List.all_eq_true, matZero_iff, Bool.not_eq_true',
    IsMatrixCertificate, IsMatrixZero, genSet, matFun]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact h1 g hg
    · intro h
      rw [← matZero_iff] at h
      simp [h] at h2
  · rintro ⟨h1, h2⟩
    refine ⟨fun g hg => h1 _ ⟨g, hg, rfl⟩, ?_⟩
    cases h : matZero (D.1 + 1) D.2 c
    · rfl
    · exact absurd ((matZero_iff _ _ _).1 h) h2

/-- Every tuple of square matrices of size `m + 1` has a code. -/
theorem exists_matData (m : ℕ) (A : Fin n → Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    ∃ M : List (List (List R)), matFun ((m, M) : MatData R) = A := by
  refine ⟨List.ofFn fun x => List.ofFn fun i => List.ofFn fun j => A x i j, ?_⟩
  funext x (i : Fin (m + 1)) (j : Fin (m + 1))
  simp only [matFun, matFun', entry, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dif_pos x.2, dif_pos i.2, dif_pos j.2, Option.getD_some]

theorem exists_certTest_iff [DecidableEq R] (G : List (PolyCode R n)) (c : PolyCode R n) :
    (∃ D, certTest G c D = true) ↔ ∃ d : ℕ, 0 < d ∧ ∃ A : Fin n → Matrix (Fin d) (Fin d) R,
      IsMatrixCertificate (genSet G) (decodePoly c) A := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D.1 + 1, Nat.succ_pos _, matFun D, (certTest_iff G c D).1 hD⟩
  · rintro ⟨d, hd, A, hA⟩
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    obtain ⟨M, hM⟩ := exists_matData m A
    exact ⟨(m, M), (certTest_iff G c (m, M)).2 (hM ▸ hA)⟩

/-! ### Computability of the tests -/

section Comp

open Computable

variable {α : Type*} [Primcodable α] [Primcodable R] (hR : IsComputableRing R)

theorem comp_eq {γ : Type*} [Primcodable γ] [DecidableEq γ] {f g : α → γ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => decide (f a = g a) :=
  (Primrec.eq (α := γ)).decide.to_comp.comp hf hg

theorem comp_getD {γ : Type*} [Primcodable γ] (x : γ) {f : α → List γ} {g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a => (f a).getD (g a) x :=
  (Primrec.list_getD x).to_comp.comp hf hg

theorem comp_range {f : α → ℕ} (hf : Computable f) : Computable fun a => List.range (f a) :=
  Primrec.list_range.to_comp.comp hf

include hR

theorem comp_cneg {f : α → PolyCode R n} (hf : Computable f) :
    Computable fun a => cneg (f a) :=
  list_map (g := fun _ (t : R × List (Fin n)) => (-t.1, t.2)) hf
    ((hR.neg.comp (fst.comp snd)).pair (snd.comp snd)).to₂

theorem comp_cmulTerm {f : α → R × List (Fin n)} {g : α → PolyCode R n} (hf : Computable f)
    (hg : Computable g) : Computable fun a => cmulTerm (f a) (g a) :=
  list_map (g := fun a (t' : R × List (Fin n)) => ((f a).1 * t'.1, (f a).2 ++ t'.2)) hg
    ((hR.mul.comp (fst.comp (hf.comp fst)) (fst.comp snd)).pair
      (list_append.comp (snd.comp (hf.comp fst)) (snd.comp snd))).to₂

theorem comp_cmul {f g : α → PolyCode R n} (hf : Computable f) (hg : Computable g) :
    Computable fun a => cmul (f a) (g a) :=
  list_flatMap (g := fun a t => cmulTerm t (g a)) hf
    (comp_cmulTerm hR snd (hg.comp fst)).to₂

theorem comp_csum [DecidableEq R] {f : α → PolyCode R n} {g : α → List (Fin n)}
    (hf : Computable f) (hg : Computable g) : Computable fun a => csum (f a) (g a) := by
  have h : Computable fun a => ((f a).map fun t => if t.2 = g a then t.1 else 0) := by
    have h1 : Computable fun p : α × (R × List (Fin n)) => if p.2.2 = g p.1 then p.2.1 else 0 :=
      (Computable.cond (comp_eq (snd.comp snd) (hg.comp fst)) (fst.comp snd)
        (const (0 : R))).of_eq fun p => by simp [Bool.cond_decide]
    exact list_map (g := fun a (t : R × List (Fin n)) => if t.2 = g a then t.1 else 0) hf h1.to₂
  exact list_sum hR.add h

theorem comp_isZero [DecidableEq R] {f : α → PolyCode R n} (hf : Computable f) :
    Computable fun a => isZero (f a) :=
  list_all (p := fun a (t : R × List (Fin n)) => decide (csum (f a) t.2 = 0)) hf
    (comp_eq (comp_csum hR (hf.comp fst) (snd.comp snd)) (const 0)).to₂

omit [CommRing R] hR in
theorem comp_gen (G : List (PolyCode R n)) {f : α → ℕ} (hf : Computable f) :
    Computable fun a => gen G (f a) :=
  comp_getD [] (const G) hf

theorem comp_expand (G : List (PolyCode R n)) {f : α → List (PolyCode R n × ℕ × PolyCode R n)}
    (hf : Computable f) : Computable fun a => expand G (f a) :=
  list_flatMap (g := fun _ (x : PolyCode R n × ℕ × PolyCode R n) =>
      cmul (cmul x.1 (gen G x.2.1)) x.2.2) hf
    (comp_cmul hR (comp_cmul hR (fst.comp snd) (comp_gen G (fst.comp (snd.comp snd))))
      (snd.comp (snd.comp snd))).to₂

theorem comp_memTest [DecidableEq R] (G : List (PolyCode R n)) :
    Computable₂ (memTest G) :=
  comp_isZero hR (list_append.comp fst (comp_cneg hR (comp_expand hR G snd)))

omit hR in
theorem comp_entry {fM : α → List (List (List R))} {fx fi fj : α → ℕ}
    (hM : Computable fM) (hx : Computable fx) (hi : Computable fi) (hj : Computable fj) :
    Computable fun a => entry (fM a) (fx a) (fi a) (fj a) :=
  comp_getD 0 (comp_getD [] (comp_getD [] hM hx) hi) hj

theorem comp_mv {fd : α → ℕ} {fM : α → List (List (List R))} {fx : α → ℕ} {fv : α → List R}
    (hd : Computable fd) (hM : Computable fM) (hx : Computable fx) (hv : Computable fv) :
    Computable fun a => mv (fd a) (fM a) (fx a) (fv a) := by
  refine list_map (g := fun a i =>
    ((List.range (fd a)).map fun k => entry (fM a) (fx a) i k * (fv a).getD k 0).sum)
    (comp_range hd) ?_
  refine (list_sum hR.add (list_map (g := fun (p : α × ℕ) (k : ℕ) =>
    entry (fM p.1) (fx p.1) p.2 k * (fv p.1).getD k 0) (comp_range (hd.comp fst)) ?_)).to₂
  exact (hR.mul.comp (comp_entry (hM.comp (fst.comp fst)) (hx.comp (fst.comp fst))
    (snd.comp fst) snd) (comp_getD 0 (hv.comp (fst.comp fst)) snd)).to₂

theorem comp_wordApply {fd : α → ℕ} {fM : α → List (List (List R))} {fw : α → List (Fin n)}
    {fv : α → List R} (hd : Computable fd) (hM : Computable fM) (hw : Computable fw)
    (hv : Computable fv) : Computable fun a => wordApply (fd a) (fM a) (fw a) (fv a) :=
  list_foldr (h := fun a (p : Fin n × List R) => mv (fd a) (fM a) p.1 p.2) hw hv
    (comp_mv hR (hd.comp fst) (hM.comp fst) (Primrec.fin_val.to_comp.comp (fst.comp snd))
      (snd.comp snd)).to₂

theorem comp_polyApply {fd : α → ℕ} {fM : α → List (List (List R))} {fc : α → PolyCode R n}
    {fv : α → List R} (hd : Computable fd) (hM : Computable fM) (hc : Computable fc)
    (hv : Computable fv) : Computable fun a => polyApply (fd a) (fM a) (fc a) (fv a) := by
  refine list_foldl (h := fun a (p : List R × (R × List (Fin n))) =>
    polyStep (fd a) (fM a) (fv a) p.1 p.2) hc (const []) ?_
  refine (list_map (g := fun (p : α × (List R × (R × List (Fin n)))) (i : ℕ) =>
    p.2.1.getD i 0 + p.2.2.1 * (wordApply (fd p.1) (fM p.1) p.2.2.2 (fv p.1)).getD i 0)
    (comp_range (hd.comp fst)) ?_).to₂
  refine (hR.add.comp (comp_getD 0 (fst.comp (snd.comp fst)) snd)
    (hR.mul.comp (fst.comp (snd.comp (snd.comp fst)))
      (comp_getD 0 (comp_wordApply hR (hd.comp (fst.comp fst)) (hM.comp (fst.comp fst))
        (snd.comp (snd.comp (snd.comp fst))) (hv.comp (fst.comp fst))) snd))).to₂

omit hR in
theorem comp_unitVec {fd fj : α → ℕ} (hd : Computable fd) (hj : Computable fj) :
    Computable fun a => (unitVec (fd a) (fj a) : List R) := by
  have h1 : Computable fun p : α × ℕ => if p.2 = fj p.1 then (1 : R) else 0 :=
    (Computable.cond (comp_eq snd (hj.comp fst)) (const (1 : R)) (const (0 : R))).of_eq
      fun p => by simp [Bool.cond_decide]
  exact list_map (g := fun a (i : ℕ) => if i = fj a then (1 : R) else 0) (comp_range hd) h1.to₂

omit hR in
theorem comp_vecZero [DecidableEq R] {fd : α → ℕ} {fv : α → List R}
    (hd : Computable fd) (hv : Computable fv) : Computable fun a => vecZero (fd a) (fv a) :=
  list_all (p := fun a (i : ℕ) => decide ((fv a).getD i 0 = 0)) (comp_range hd)
    (comp_eq (comp_getD 0 (hv.comp fst) snd) (const 0)).to₂

theorem comp_matZero [DecidableEq R] {fd : α → ℕ} {fM : α → List (List (List R))}
    {fc : α → PolyCode R n} (hd : Computable fd) (hM : Computable fM) (hc : Computable fc) :
    Computable fun a => matZero (fd a) (fM a) (fc a) :=
  list_all (p := fun a (j : ℕ) => vecZero (fd a) (polyApply (fd a) (fM a) (fc a)
      (unitVec (fd a) j))) (comp_range hd)
    (comp_vecZero (hd.comp fst) (comp_polyApply hR (hd.comp fst) (hM.comp fst) (hc.comp fst)
      (comp_unitVec (hd.comp fst) snd))).to₂

theorem comp_certTest [DecidableEq R] (G : List (PolyCode R n)) :
    Computable₂ (certTest G) := by
  show Computable fun p : PolyCode R n × MatData R => certTest G p.1 p.2
  have hd : Computable fun p : PolyCode R n × MatData R => p.2.1 + 1 :=
    succ.comp (fst.comp snd)
  have hM : Computable fun p : PolyCode R n × MatData R => p.2.2 := snd.comp snd
  have h : Computable fun p : PolyCode R n × MatData R =>
      (G.all fun g => matZero (p.2.1 + 1) p.2.2 g) && !matZero (p.2.1 + 1) p.2.2 p.1 :=
    have h1 : Computable fun p : PolyCode R n × MatData R =>
        G.all fun g => matZero (p.2.1 + 1) p.2.2 g :=
      list_all (p := fun (p : PolyCode R n × MatData R) (g : PolyCode R n) =>
        matZero (p.2.1 + 1) p.2.2 g) (const G)
        (comp_matZero hR (hd.comp fst) (hM.comp fst) snd).to₂
    have h2 : Computable fun p : PolyCode R n × MatData R => matZero (p.2.1 + 1) p.2.2 p.1 :=
      comp_matZero hR hd hM fst
    Primrec.and.to_comp.comp h1 (Primrec.not.to_comp.comp h2)
  refine h.of_eq fun p => ?_
  rfl

end Comp

end Decidability

/-- **Proposition 18**: if `R` is a computable ring and the ideal generated by the
polynomials coded by `G` is matrix certifiable over `R`, then the membership problem of this
ideal is decidable. -/
theorem prop_decidable {R : Type*} [CommRing R] [Primcodable R] (hR : IsComputableRing R)
    {n : ℕ} (G : List (PolyCode R n))
    (hG : MatrixCertifiable {g : FreeAlgebra R (Fin n) | ∃ c ∈ G, g = decodePoly c}) :
    ComputablePred fun c : PolyCode R n =>
      decodePoly c ∈
        TwoSidedIdeal.span {g : FreeAlgebra R (Fin n) | ∃ c ∈ G, g = decodePoly c} := by
  classical
  refine decidable_of_matrixCertifiable decodePoly _ ?_ ?_ hG
  · exact (Decidability.re_exists (Decidability.comp_memTest hR G)).of_eq fun c =>
      (Decidability.mem_span_iff_exists_memTest G c).symm
  · exact (Decidability.re_exists (Decidability.comp_certTest hR G)).of_eq fun c =>
      Decidability.exists_certTest_iff G c

end MatrixCertificates
