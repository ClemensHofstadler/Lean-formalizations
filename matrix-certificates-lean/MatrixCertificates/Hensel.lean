import MatrixCertificates.AlgModel

/-!
# Hensel lifting: Proposition 41, and the search of Algorithm 3 for one system

This file proves Proposition 41 (correctness of Algorithm 2, Hensel lifting) as
`hensel_algorithm_correct`. It also proves the completeness of the search of Algorithm 3 for a
single system of integer polynomials, which is the core of the proof of Theorem 42
(`thm_completeness` in `Completeness.lean`). Algorithm 3 is modelled as in `AlgModel.lean`.
Everything is proved outright; no result from the literature enters as a hypothesis.

## Main definitions

* `shift h a c`: the polynomial `h(a + c y)`.
* `affinePart g`: the constant term of `g` together with all its linear terms (Algorithm 2,
  line 2).

## Main results

* `hensel_algorithm_correct`: Proposition 41. Proved. For a zero `a` of the system modulo `M`,
  the lifts of `a` are exactly the points `a + M b` where `b` solves the linear system
  `H_i / M ≡ 0 mod M` of Algorithm 2, line 3.

## Auxiliary lemmas

* For the proof of Proposition 41: `Hensel.Sge` (all monomials have degree at least `k`) and
  `Hensel.lin` (the linear part `∑_j ∂_j h(a) y_j`) with their lemmas, the expansion
  `Hensel.shift_decomp` of `h(a + M y)` (Equation (3) of the paper), `Hensel.eval_shift`,
  `affinePart_shift` (the affine part of `h(a + M y)` is `h(a) + M ∑_j ∂_j h(a) y_j`), and
  `hensel_step` (Proposition 41 for one polynomial).
* For the proof of Theorem 42: `Hensel.toPadicInt` and `Hensel.res` with their lemmas (residues
  of a rational point modulo the powers of a prime that divides none of its denominators),
  `algOutput_isRatZero` (every output of the search is a zero over `ℚ`, by the verification in
  Algorithm 3, line 7), and `system_complete` and `exists_parameters` (a rational zero `b` is
  returned for every prime `p` that divides no denominator of `b` and every sufficiently large
  number `N` of lifting steps). `thm_completeness` uses `algOutput_isRatZero` and
  `exists_parameters`.

## Notes on the formalization

* The paper writes the modulus of Algorithm 2 as `p ^ M`. In this file the modulus is a natural
  number named `M` (any `M`, also `M = 0`, and not necessarily a prime power); so the Lean `M`
  stands for the paper's `p ^ M`, and `M ^ 2` for `p ^ (2M)`. The variables `y` are the same
  variables `X j` as those of `h` (index type `σ`).
* `hensel_step` is proved via the decomposition `h(a + M y) = h(a) + M L(y) + M² T(y)` with
  `L = ∑_j ∂_j h(a) y_j` and `T` containing only monomials of degree `≥ 2`
  (`Hensel.shift_decomp`, by induction on `h`); this is Equation (3) of the paper, with
  `q_{i,1} = L` and the terms of degree `≥ 2` collected in `T`.
* `system_complete` (proof of Theorem 42: "`b` has a residue modulo every power of `p`") uses
  `p`-adic integers: `b x` is viewed in `ℤ_[p]` and reduced by `PadicInt.toZModPow`; the chain of
  residues is `c j = res (2 ^ j)`. The bound `N₀` is explicit: the maximum of `2 num² + 2 den²`
  over the entries of `b`.
* `exists_parameters` chooses a prime larger than the product of all denominators.
-/

namespace MatrixCertificates

open MvPolynomial

/-- `h(a + c y) ∈ ℤ[y]`. -/
noncomputable def shift {σ : Type*} (h : MvPolynomial σ ℤ) (a : σ → ℤ) (c : ℤ) :
    MvPolynomial σ ℤ :=
  bind₁ (fun i => C (a i) + C c * X i) h

/-- The affine part of a polynomial: its constant term together with all terms that are linear
(Algorithm 2, line 2). -/
noncomputable def affinePart {σ : Type*} (g : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  homogeneousComponent 0 g + homogeneousComponent 1 g

namespace Hensel

variable {σ : Type*}

/-- All monomials in the support of `T` have degree at least `k`. -/
def Sge (k : ℕ) (T : MvPolynomial σ ℤ) : Prop :=
  ∀ s ∈ T.support, k ≤ s.degree

lemma Sge_zero (T : MvPolynomial σ ℤ) : Sge 0 T := fun _ _ => Nat.zero_le _

lemma Sge_mono {k l : ℕ} (hkl : k ≤ l) {T : MvPolynomial σ ℤ} (hT : Sge l T) : Sge k T :=
  fun s hs => hkl.trans (hT s hs)

lemma Sge_add {k : ℕ} {T T' : MvPolynomial σ ℤ} (hT : Sge k T) (hT' : Sge k T') :
    Sge k (T + T') := by
  classical
  intro s hs
  rcases Finset.mem_union.1 (support_add hs) with h | h
  · exact hT s h
  · exact hT' s h

lemma Sge_mul {k l : ℕ} {T T' : MvPolynomial σ ℤ} (hT : Sge k T) (hT' : Sge l T') :
    Sge (k + l) (T * T') := by
  classical
  intro s hs
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 (support_mul T T' hs)
  rw [map_add]
  exact Nat.add_le_add (hT u hu) (hT' v hv)

lemma Sge_X (i : σ) : Sge 1 (X i : MvPolynomial σ ℤ) := by
  intro s hs
  rw [support_X, Finset.mem_singleton] at hs
  subst hs
  simp [Finsupp.degree_single]

lemma Sge_sum {ι : Type*} (S : Finset ι) {k : ℕ} (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ S, Sge k (f i)) : Sge k (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro s hs; simp at hs
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact Sge_add (hf j (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma homogeneousComponent_Sge {k n : ℕ} (hn : n < k) {T : MvPolynomial σ ℤ} (hT : Sge k T) :
    homogeneousComponent n T = 0 := by
  apply homogeneousComponent_eq_zero'
  intro d hd h
  have := hT d hd
  omega

/-- The linear part `∑_j ∂_j h(a) y_j`. -/
noncomputable def lin [Fintype σ] (h : MvPolynomial σ ℤ) (a : σ → ℤ) : MvPolynomial σ ℤ :=
  ∑ j, C (eval a (pderiv j h)) * X j

lemma lin_homog [Fintype σ] (h : MvPolynomial σ ℤ) (a : σ → ℤ) :
    (lin h a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j

lemma lin_Sge [Fintype σ] (h : MvPolynomial σ ℤ) (a : σ → ℤ) : Sge 1 (lin h a) :=
  Sge_sum _ _ fun j _ => by simpa using Sge_mul (Sge_zero (C (eval a (pderiv j h)))) (Sge_X j)

lemma lin_add [Fintype σ] (p q : MvPolynomial σ ℤ) (a : σ → ℤ) :
    lin (p + q) a = lin p a + lin q a := by
  simp [lin, map_add, add_mul, Finset.sum_add_distrib]

lemma lin_C [Fintype σ] (c : ℤ) (a : σ → ℤ) : lin (C c) a = 0 := by
  simp [lin]

lemma lin_mul_X [Fintype σ] (p : MvPolynomial σ ℤ) (i : σ) (a : σ → ℤ) :
    lin (p * X i) a = C (a i) * lin p a + C (eval a p) * X i := by
  classical
  simp only [lin, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
    Finset.mul_sum]
  rw [Finset.sum_congr rfl (g := fun j => C (a i) * (C (eval a (pderiv j p)) * X j) +
    (if i = j then C (eval a p) * X i else 0))]
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  · intro j _
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]; ring

/-- The expansion `h(a + M y) = h(a) + M L(y) + M² T(y)` with `L = lin h a` and `T` of order
`≥ 2`, the main step of the proof of Proposition 41 (used by `affinePart_shift` and
`hensel_step`). It is Equation (3) of the paper, with the terms of degree `≥ 2` collected in
`T`. -/
lemma shift_decomp [Fintype σ] (h : MvPolynomial σ ℤ) (a : σ → ℤ) (M : ℤ) :
    ∃ T : MvPolynomial σ ℤ, Sge 2 T ∧
      shift h a M = C (eval a h) + C M * lin h a + C (M ^ 2) * T := by
  induction h using MvPolynomial.induction_on with
  | C c => exact ⟨0, fun s hs => by simp at hs, by rw [lin_C]; simp [shift]⟩
  | add p q hp hq =>
    obtain ⟨T, hT, eT⟩ := hp
    obtain ⟨T', hT', eT'⟩ := hq
    refine ⟨T + T', Sge_add hT hT', ?_⟩
    rw [show shift (p + q) a M = shift p a M + shift q a M by simp [shift], eT, eT', lin_add]
    simp only [map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨T, hT, eT⟩ := hp
    refine ⟨lin p a * X i + C (a i) * T + C M * T * X i, ?_, ?_⟩
    · refine Sge_add (Sge_add ?_ ?_) ?_
      · exact Sge_mul (lin_Sge p a) (Sge_X i)
      · simpa using Sge_mul (Sge_zero (C (a i))) hT
      · exact Sge_mono (by norm_num) (Sge_mul (Sge_mul (Sge_zero (C M)) hT) (Sge_X i))
    · have e1 : shift (p * X i) a M = shift p a M * (C (a i) + C M * X i) := by
        simp [shift]
      rw [e1, eT, lin_mul_X]
      simp only [map_mul, eval_X, map_pow]
      ring

lemma eval_shift (h : MvPolynomial σ ℤ) (a b : σ → ℤ) (M : ℤ) :
    eval b (shift h a M) = eval (a + M • b) h := by
  simp only [shift]
  induction h using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, bind₁_X_right]
    simp

end Hensel

open Hensel

/-- The affine part of `h(a + M y)` explicitly: `h(a) + M ∑_j ∂_j h(a) y_j`. Used in the proof
of `hensel_step`. -/
theorem affinePart_shift {σ : Type*} [Fintype σ] (h : MvPolynomial σ ℤ) (a : σ → ℤ) (M : ℤ) :
    affinePart (shift h a M) = C (eval a h) + C M * ∑ j, C (eval a (pderiv j h)) * X j := by
  obtain ⟨T, hT, eT⟩ := shift_decomp h a M
  have hL : lin h a ∈ homogeneousSubmodule σ ℤ 1 := lin_homog h a
  rw [affinePart, eT]
  have hC : C (eval a h) ∈ homogeneousSubmodule σ ℤ 0 := isHomogeneous_C _ _
  simp only [map_add, homogeneousComponent_C_mul, homogeneousComponent_of_mem hL,
    homogeneousComponent_of_mem hC, homogeneousComponent_Sge (n := 0) (by norm_num) hT,
    homogeneousComponent_Sge (n := 1) (by norm_num) hT]
  simp [lin]

/-- Proposition 41 for one polynomial, from which `hensel_algorithm_correct` follows: if
`h(a) ≡ 0 mod M`, then the affine part `H` of `h(a + M y)` is divisible by `M`, `H / M` has
total degree at most 1, and `a + M b` is a zero of `h` modulo `M²` if and only if `b` is a zero
of `H / M` modulo `M`. (The Lean `M` is the modulus `p ^ M` of Algorithm 2.) -/
theorem hensel_step {σ : Type*} [Finite σ] (h : MvPolynomial σ ℤ) (a : σ → ℤ) (M : ℕ)
    (ha : (M : ℤ) ∣ eval a h) :
    ∃ G : MvPolynomial σ ℤ, affinePart (shift h a M) = C (M : ℤ) * G ∧ G.totalDegree ≤ 1 ∧
      ∀ b : σ → ℤ, ((M : ℤ) ^ 2 ∣ eval (a + (M : ℤ) • b) h ↔ (M : ℤ) ∣ eval b G) := by
  have := Fintype.ofFinite σ
  obtain ⟨e, he⟩ := ha
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    refine ⟨0, by rw [affinePart_shift]; simp [he], by simp, fun b => ?_⟩
    simp only [Nat.cast_zero, zero_smul, add_zero] at he ⊢
    simp [he]
  obtain ⟨T, -, eT⟩ := shift_decomp h a M
  refine ⟨C e + lin h a, ?_, ?_, fun b => ?_⟩
  · rw [affinePart_shift, he, ← lin, map_mul]
    ring
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_C e).trans_le (Nat.zero_le 1)
    · exact (lin_homog h a).totalDegree_le
  · have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [← eval_shift, eT]
    simp only [map_add, map_mul, eval_C, he]
    have : (M : ℤ) * e + M * eval b (lin h a) + M ^ 2 * eval b T =
        M * (e + eval b (lin h a)) + M ^ 2 * eval b T := by ring
    rw [this, pow_two, dvd_add_left (dvd_mul_right _ _), mul_dvd_mul_iff_left hM0]

/-- **Proposition 41**: Algorithm 2 is correct. For a zero `a` of the system modulo `M`, the
affine parts `H_k` of `h_k(a + M y)` are divisible by `M`, and the lifts of `a` modulo `M²` are
exactly the points `a + M b` where `b` solves the linear system `H_k / M ≡ 0 mod M`
(Algorithm 2, line 3). (The Lean `M` is the modulus `p ^ M` of Algorithm 2.) -/
theorem hensel_algorithm_correct {σ : Type*} [Finite σ] {κ : Type*}
    (h : κ → MvPolynomial σ ℤ) (a : σ → ℤ) (M : ℕ) (ha : IsZeroMod h M a) :
    ∃ G : κ → MvPolynomial σ ℤ, (∀ k, affinePart (shift (h k) a M) = C (M : ℤ) * G k) ∧
      (∀ k, (G k).totalDegree ≤ 1) ∧
      ∀ a' : σ → ℤ, IsLift h M a a' ↔
        ∃ b : σ → ℤ, a' = a + (M : ℤ) • b ∧ ∀ k, (M : ℤ) ∣ eval b (G k) := by
  choose G hG1 hG2 hG3 using fun k => hensel_step (h k) a M (ha k)
  refine ⟨G, hG1, hG2, fun a' => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨b, rfl⟩, hz⟩
    refine ⟨b, rfl, fun k => (hG3 k b).1 ?_⟩
    have := hz k
    push_cast at this
    exact this
  · rintro ⟨b, rfl, hb⟩
    refine ⟨⟨b, rfl⟩, fun k => ?_⟩
    push_cast
    exact (hG3 k b).2 (hb k)

namespace Hensel

lemma map_aeval_int {σ A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (v : σ → A)
    (P : MvPolynomial σ ℤ) : f (aeval v P) = aeval (f ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma cast_eval {σ B : Type*} [CommRing B] (c : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval c P : ℤ) : B) = aeval (fun x => (c x : B)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section padic

variable {p : ℕ} [Fact p.Prime] {σ : Type*}

/-- A rational number whose denominator is not divisible by `p`, as a `p`-adic integer. -/
noncomputable def toPadicInt (q : ℚ) (hq : ¬ p ∣ q.den) : ℤ_[p] :=
  ⟨(q : ℚ_[p]), Padic.norm_rat_le_one hq⟩

lemma toPadicInt_mul_den (q : ℚ) (hq : ¬ p ∣ q.den) :
    toPadicInt q hq * (q.den : ℤ_[p]) = (q.num : ℤ_[p]) := by
  apply PadicInt.ext
  rw [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_intCast]
  show (q : ℚ_[p]) * (q.den : ℚ_[p]) = (q.num : ℚ_[p])
  exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[p]) (Rat.mul_den_eq_num q)

/-- An integer representative of the residue of `b x` modulo `p ^ n`. -/
noncomputable def res (n : ℕ) (b : σ → ℚ) (hb : ∀ x, ¬ p ∣ (b x).den) (x : σ) : ℤ :=
  ((PadicInt.toZModPow n (toPadicInt (b x) (hb x))).val : ℤ)

lemma res_cast (n : ℕ) (b : σ → ℚ) (hb : ∀ x, ¬ p ∣ (b x).den) (x : σ) :
    ((res n b hb x : ℤ) : ZMod (p ^ n)) = PadicInt.toZModPow n (toPadicInt (b x) (hb x)) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [res, Int.cast_natCast, ZMod.natCast_zmod_val]

lemma res_zero {κ : Type*} (h : κ → MvPolynomial σ ℤ) (n : ℕ) (b : σ → ℚ)
    (hb : ∀ x, ¬ p ∣ (b x).den) (hz : IsRatZero h b) (k : κ) :
    ((p ^ n : ℕ) : ℤ) ∣ eval (res n b hb) (h k) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, cast_eval]
  have e1 : (fun x => ((res n b hb x : ℤ) : ZMod (p ^ n))) =
      (PadicInt.toZModPow n) ∘ fun x => toPadicInt (b x) (hb x) :=
    funext fun x => res_cast n b hb x
  rw [e1, ← map_aeval_int]
  have e2 : aeval (fun x => toPadicInt (b x) (hb x)) (h k) = 0 := by
    apply PadicInt.ext
    rw [PadicInt.coe_zero]
    show PadicInt.Coe.ringHom (aeval (fun x => toPadicInt (b x) (hb x)) (h k)) = 0
    rw [map_aeval_int]
    have e3 : (PadicInt.Coe.ringHom ∘ fun x => toPadicInt (b x) (hb x)) =
        (Rat.castHom ℚ_[p]) ∘ b := funext fun x => rfl
    rw [e3, ← map_aeval_int, hz k, map_zero]
  rw [e2, map_zero]

lemma res_recon (n : ℕ) (b : σ → ℚ) (hb : ∀ x, ¬ p ∣ (b x).den) (x : σ) :
    ((p ^ n : ℕ) : ℤ) ∣ (b x).num - res n b hb x * ((b x).den : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [res_cast]
  have := congrArg (PadicInt.toZModPow n) (toPadicInt_mul_den (b x) (hb x))
  rw [map_mul, map_natCast, map_intCast] at this
  rw [← this, sub_self]

lemma res_sub {n n' : ℕ} (hnn : n ≤ n') (b : σ → ℚ) (hb : ∀ x, ¬ p ∣ (b x).den) (x : σ) :
    ((p ^ n : ℕ) : ℤ) ∣ res n' b hb x - res n b hb x := by
  have h1 := res_recon n b hb x
  have h2 := (Int.natCast_dvd_natCast.2 (pow_dvd_pow p hnn)).trans (res_recon n' b hb x)
  have h3 : ((p ^ n : ℕ) : ℤ) ∣ (res n' b hb x - res n b hb x) * ((b x).den : ℤ) := by
    have : (res n' b hb x - res n b hb x) * ((b x).den : ℤ) =
        ((b x).num - res n b hb x * (b x).den) - ((b x).num - res n' b hb x * (b x).den) := by
      ring
    rw [this]
    exact dvd_sub h1 h2
  have hc : IsCoprime ((p ^ n : ℕ) : ℤ) ((b x).den : ℤ) :=
    Nat.isCoprime_iff_coprime.2
      (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 (hb x)))
  exact hc.dvd_of_dvd_mul_right h3

end padic

end Hensel

/-- Every output of the search is a zero over `ℚ` (by the final verification in Algorithm 3,
line 7). Used in the proof of Theorem 42 (`thm_completeness`). -/
theorem algOutput_isRatZero {σ : Type*} {κ : Type*} (h : κ → MvPolynomial σ ℤ) (p N : ℕ)
    (b : σ → ℚ) (hb : AlgOutput h p N b) : IsRatZero h b :=
  hb.choose_spec.2.2

/-- **Proof of Theorem 42**, for a system of integer polynomials: a rational zero `b` is returned
for every prime `p` that divides no denominator of `b` and every sufficiently large number `N`
of lifting steps. -/
theorem system_complete {σ : Type*} [Finite σ] {κ : Type*} (h : κ → MvPolynomial σ ℤ)
    (b : σ → ℚ) (hb : IsRatZero h b) (p : ℕ) (hp : p.Prime) (hpb : ∀ x, ¬ p ∣ (b x).den) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → AlgOutput h p N b := by
  have := Fact.mk hp
  have := Fintype.ofFinite σ
  let B : ℕ := Finset.univ.sup fun x => (2 * (b x).num ^ 2 + 2 * ((b x).den : ℤ) ^ 2).toNat
  refine ⟨B, fun N hN => ?_⟩
  let c : ℕ → σ → ℤ := fun j => res (p := p) (2 ^ j) b hpb
  have hbig : (B : ℤ) < ((p ^ 2 ^ N : ℕ) : ℤ) := by
    have h1 : N < 2 ^ N := N.lt_two_pow_self
    have h2 : 2 ^ N ≤ p ^ N := Nat.pow_le_pow_left hp.two_le N
    have h3 : p ^ N ≤ p ^ 2 ^ N := Nat.pow_le_pow_right hp.pos h1.le
    exact_mod_cast (lt_of_le_of_lt hN (lt_of_lt_of_le h1 (h2.trans h3)))
  refine ⟨c, ⟨fun k => ?_, fun j _ => ⟨?_, fun k => ?_⟩⟩, fun x => ⟨?_, ?_, ?_⟩, hb⟩
  · have e : c 0 = res 1 b hpb := by simp only [c, pow_zero]
    have := res_zero h 1 b hpb hb k
    rw [pow_one] at this
    rw [e]
    exact this
  · choose t ht using fun x =>
      res_sub (p := p) (Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_succ j)) b hpb x
    refine ⟨t, funext fun x => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
    linarith [ht x]
  · have e : (p ^ 2 ^ j) ^ 2 = p ^ 2 ^ (j + 1) := by rw [← pow_mul, pow_succ]
    rw [e]
    exact res_zero h (2 ^ (j + 1)) b hpb hb k
  · have hx := Finset.le_sup (f := fun x => (2 * (b x).num ^ 2 + 2 * ((b x).den : ℤ) ^ 2).toNat)
      (Finset.mem_univ x)
    have hx' : 2 * (b x).num ^ 2 + 2 * ((b x).den : ℤ) ^ 2 ≤ (B : ℤ) :=
      (Int.self_le_toNat _).trans (by exact_mod_cast hx)
    nlinarith [sq_nonneg ((b x).den : ℤ)]
  · have hx := Finset.le_sup (f := fun x => (2 * (b x).num ^ 2 + 2 * ((b x).den : ℤ) ^ 2).toNat)
      (Finset.mem_univ x)
    have hx' : 2 * (b x).num ^ 2 + 2 * ((b x).den : ℤ) ^ 2 ≤ (B : ℤ) :=
      (Int.self_le_toNat _).trans (by exact_mod_cast hx)
    nlinarith [sq_nonneg (b x).num]
  · exact res_recon (2 ^ N) b hpb x

/-- **Proof of Theorem 42**, for a system of integer polynomials: every rational zero is returned
for suitable parameters `p` (a prime) and `N`. Used in `thm_completeness`. -/
theorem exists_parameters {σ : Type*} [Finite σ] {κ : Type*} (h : κ → MvPolynomial σ ℤ)
    (b : σ → ℚ) (hb : IsRatZero h b) : ∃ p N : ℕ, p.Prime ∧ AlgOutput h p N b := by
  have := Fintype.ofFinite σ
  obtain ⟨p, hDp, hp⟩ := Nat.exists_infinite_primes ((∏ x, (b x).den) + 1)
  have hpb : ∀ x, ¬ p ∣ (b x).den := by
    intro x hdvd
    have h1 : (b x).den ∣ ∏ x, (b x).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
    have h2 : 0 < ∏ x, (b x).den := Finset.prod_pos fun x _ => (b x).pos
    have := Nat.le_of_dvd h2 (hdvd.trans h1)
    omega
  obtain ⟨N₀, hN⟩ := system_complete h b hb p hp hpb
  exact ⟨p, N₀, hp, hN N₀ le_rfl⟩

end MatrixCertificates
