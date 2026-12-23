import MatrixCertificates.FieldExt
import MatrixCertificates.Hensel
import MatrixCertificates.Ansatz

/-!
# Completeness of Algorithm 3: Theorem 42

This file proves Theorem 42 (Section 5.3): if there is a `Q`-matrix certificate of
non-membership over some field of characteristic zero, then Algorithm 3 returns a `Q`-matrix
certificate over `ℚ` for suitable parameters `(D, p, N)`. Everything is proved outright; no
result from the literature enters as a hypothesis.

## Main results

* `thm_completeness`: Theorem 42. Proved.

## Auxiliary lemmas

* `AlgOutput.comp`: a successful run of the search for a system is a successful run for every
  subfamily of its equations. Used in the proof of `thm_completeness`.

## Notes on the formalization

* Algorithm 3 is modelled as in `AlgModel.lean`, whose module docstring compares the model with
  the algorithm line by line: a successful run of lines 2 to 9 for a system `h` with the prime
  `p` and `N` lifting steps that returns the point `b` is `AlgOutput h p N b`, and the algorithm
  returns `⊥` (line 10) if and only if there is no such run. Line 1 (the ansatz and the system
  with integer coefficients) is modelled by `IsIntegerAnsatzSystem` (`Ansatz.lean`); since the
  paper does not say how the denominators are cleared, the theorem is stated for every system
  `h` that line 1 may compute. Such systems exist (`exists_integerAnsatzSystem`). Line 8
  (translation of `b` into a matrix representation) is `repOfPoint`.
* The conclusion of `thm_completeness` has two parts: for every such `h` there is a successful
  run (so the algorithm does not return `⊥`), and every point that a successful run returns is
  translated into a `Q`-matrix certificate over `ℚ`. Together they say that the algorithm returns
  a `Q`-matrix certificate over `ℚ`, whichever successful run it finds first (the proof of
  Theorem 42: "either the one given by `b` or one that it finds before"). The parameters
  `(D, p, N)` do not depend on the choice of `h`.
* Comparison with Theorem 42, hypothesis by hypothesis:
  - Theorem 42 assumes that `f, f_1, …, f_r ∈ ℚ⟨X⟩` are compatible with `Q`. Here `f` and the
    family `F` are arbitrary elements of `ℚ⟨X⟩` with given positions (`(v, w)` for `f`,
    `pos i` for `F i`); compatibility is not needed. The family `F` is indexed by an arbitrary
    type `ι` (not necessarily finite). The set `X` of indeterminates is finite (`[Finite X]`);
    the set `V` of vertices is arbitrary.
  - "a `Q`-matrix certificate of non-membership over some field of characteristic zero": a field
    `L` with `CharZero L` and a `Q`-matrix certificate for the images of `f` and `F` in
    `L⟨X⟩` (`baseChange`), with some dimensions `d`.
  - "there are parameters `(D, p, N)`": `D : V → ℕ`, a prime `p` and `N : ℕ`. The condition
    `d_v ≥ 1` on `D` is part of the conclusion `IsQCertificate`.
* Proof: Corollary 34 (`qCertificate_of_extension` in `FieldExt.lean`) gives a certificate over
  `ℚ`, the correspondence of Section 5.1 (`exists_ansatz_zero_of_isQCertificate` in
  `Ansatz.lean`) turns it into a rational zero `b` of every integer system for the ansatz, and
  `exists_parameters` (`Hensel.lean`) gives `p` and `N` for which `b` is returned. To obtain
  parameters that work for every `h`, `exists_parameters` is applied to the union of all integer
  systems for the ansatz, and `AlgOutput.comp` restricts the run to each of them. Finally,
  `algOutput_isRatZero` (`Hensel.lean`) and `isQCertificate_of_ansatz_zero` (`Ansatz.lean`)
  translate every returned point into a `Q`-matrix certificate over `ℚ`.
-/

namespace MatrixCertificates

open MvPolynomial FreeAlgebra

universe v w

section Completeness

/-- A successful run of the search for a system is a successful run for every subfamily of its
equations. Used in the proof of Theorem 42 (`thm_completeness`). -/
theorem AlgOutput.comp {σ : Type*} {κ κ' : Type*} (H : κ' → MvPolynomial σ ℤ) (g : κ → κ')
    {p N : ℕ} {b : σ → ℚ} (hb : AlgOutput H p N b) : AlgOutput (fun k => H (g k)) p N b := by
  obtain ⟨c, ⟨h0, hl⟩, hr, hz⟩ := hb
  exact ⟨c, ⟨fun k => h0 (g k), fun j hj => ⟨(hl j hj).1, fun k => (hl j hj).2 (g k)⟩⟩, hr,
    fun k => hz (g k)⟩

/-- **Theorem 42**: if there is a `Q`-matrix certificate of non-membership for `f` and
`(f_1, …, f_r)` over some field `L` of characteristic zero, then there are parameters
`(D, p, N)` for which Algorithm 3 returns a `Q`-matrix certificate over `ℚ`.

The algorithm is modelled as in `AlgModel.lean`: for the system `h` that it computes in line 1
(any system of integer polynomials obtained from the ansatz with dimensions `D` by clearing
denominators, `IsIntegerAnsatzSystem`), the search has a successful run (`AlgOutput`), so the
algorithm does not return `⊥`, and every point that a successful run returns is translated into
a `Q`-matrix certificate over `ℚ`. The parameters do not depend on the choice of `h`. The
compatibility of `f, f_1, …, f_r` with `Q` is not needed. -/
theorem thm_completeness {X : Type v} [Finite X] {V : Type w} [DecidableEq V] (Q : XQuiver X V)
    {ι : Type*} (F : ι → FreeAlgebra ℚ X) (pos : ι → V × V) (f : FreeAlgebra ℚ X) (v w : V)
    {L : Type*} [Field L] [CharZero L]
    (hcert : ∃ (d : V → ℕ) (φ : ∀ x, Vec L (d (Q.s x)) →ₗ[L] Vec L (d (Q.t x))),
      IsQCertificate Q d φ (fun i => (baseChange (F i) : FreeAlgebra L X)) pos
        (baseChange f) v w) :
    ∃ (D : V → ℕ) (p N : ℕ), p.Prime ∧
      ∀ h : AnsatzEq D pos → MvPolynomial (AnsatzVar Q D v w) ℤ,
        IsIntegerAnsatzSystem Q D F pos f v w h →
          (∃ b, AlgOutput h p N b) ∧
          ∀ b, AlgOutput h p N b → IsQCertificate Q D (repOfPoint Q D v w b) F pos f v w := by
  obtain ⟨D, φ, hφ⟩ := qCertificate_of_extension Q F pos f v w hcert
  obtain ⟨b, -, hb⟩ := exists_ansatz_zero_of_isQCertificate Q D F pos f v w φ hφ
  -- all equations of all integer systems for the ansatz, as one system
  let S := {h : AnsatzEq D pos → MvPolynomial (AnsatzVar Q D v w) ℤ //
    IsIntegerAnsatzSystem Q D F pos f v w h}
  let H : S × AnsatzEq D pos → MvPolynomial (AnsatzVar Q D v w) ℤ := fun k => k.1.1 k.2
  have hH : IsRatZero H b := fun k => hb k.1.1 k.1.2 k.2
  obtain ⟨p, N, hp, hout⟩ := exists_parameters H b hH
  refine ⟨D, p, N, hp, fun h hh => ⟨⟨b, ?_⟩, fun b' hb' => ?_⟩⟩
  · exact AlgOutput.comp H (fun e => (⟨⟨h, hh⟩, e⟩ : S × AnsatzEq D pos)) hout
  · exact isQCertificate_of_ansatz_zero Q D F pos f v w hφ.1 h hh b'
      (algOutput_isRatZero h p N b' hb')

end Completeness

end MatrixCertificates
