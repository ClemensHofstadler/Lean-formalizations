import MatrixCertificates.Basics

/-!
# A model of Algorithms 2 and 3 of Section 5 (definitions only)

This file models the search of Section 5.2 and Algorithm 3 for a system `h_1 = ⋯ = h_k = 0` of
commutative polynomial equations with integer coefficients by a relation between the input
`(h, p, N)` and a returned point `b`. The algorithms are not implemented; the file only states
what a successful run is. The unknowns are indexed by a type `σ`, the equations by a type `κ`.

The file contains no numbered result of the paper. Its definitions are used in the statements
of Proposition 41 (`IsZeroMod` and `IsLift`, in `hensel_algorithm_correct` in `Hensel.lean`)
and of Theorem 42 (`AlgOutput`, in `thm_completeness` in `Completeness.lean`).

## Main definitions

* `IsZeroMod h m a`: `a` is a common zero of the system modulo `m`.
* `IsLift h m a a'`: `a'` is a lift of `a` from the modulus `m` to the modulus `m ^ 2`, in the
  sense of Section 5.2 (before Algorithm 2).
* `IsHenselChain h p N c`: a zero modulo `p` followed by `N` Hensel lifting steps.
* `IsRatRecon m r q`: `q` is the rational reconstruction of the residue `r` modulo `m`.
* `IsRatZero h b`: `b` is a common zero of the system over `ℚ`.
* `AlgOutput h p N b`: a successful run of Algorithm 3, lines 2 to 9, with the prime `p` and `N`
  lifting steps, that returns the point `b`.

## Notes on the formalization

How Algorithm 3 is modelled, line by line (input: the system `h`, a prime `p` and `N ∈ ℕ`; the
dimensions `D` and the ansatz of line 1 are treated in `Ansatz.lean` and `Completeness.lean`):

* Line 2 ("for every solution `a` modulo `p`"): `c 0` with `IsZeroMod h p (c 0)`. How the
  solutions modulo `p` are computed (a SAT solver for `p = 2`, a solver over `ℤ_p` for other
  primes) is not modelled: `c 0` is some zero modulo `p`. Since the loop runs over every
  solution, a run may start from any of them.
* Line 3 ("for all possible Hensel lifts `ã` of `a` to `ℤ_{p^{2^N}}`"): `N` applications of
  Algorithm 2, with all solutions `b` of its linear system (Algorithm 2, line 3). By
  Proposition 41 (`hensel_algorithm_correct` in `Hensel.lean`) the points that Algorithm 2 can
  return for the modulus `p ^ M` are exactly the lifts of `a` modulo `p ^ (2M)`, so a step is
  modelled by its specification `IsLift`, and the `j`-th step goes from `p ^ (2 ^ j)` to
  `p ^ (2 ^ (j + 1))`. The linear algebra of Algorithm 2 is not modelled here.
* Lines 4 to 6 (rational reconstruction): every coordinate `c N x` is reconstructed to `b x`
  with `IsRatRecon (p ^ 2 ^ N)`; reconstruction succeeds if every coordinate has a
  reconstruction.
* Line 7 (verification): `IsRatZero h b`.
* Lines 8 and 9 (translation into a matrix representation and return): `repOfPoint` in
  `Ansatz.lean`, used in `thm_completeness`.
* Line 10 (`⊥`): the algorithm returns `⊥` if and only if there is no `b` with
  `AlgOutput h p N b`. All loops range over finite sets of residues, so the algorithm returns
  a point if and only if there is a successful run.

What the model leaves out:

* `AlgOutput` is a relation, not a function: the order of the loops, and hence which of
  several candidates is returned first, is not modelled. Statements about the output are
  therefore stated for every `b` with `AlgOutput h p N b`.
* The option of the implementation to pick only a single random lift in each lifting step
  (Section 5.3, after Theorem 42) is not modelled; the model considers all lifts.
* The restriction of the lifting variables for `p = 2` (Section 5.2, end) is not part of the
  model.
* Residues are represented by arbitrary integer representatives; the definitions do not depend
  on the choice of the representatives.
* The paper does not fix the bounds of rational reconstruction; it refers to
  von zur Gathen and Gerhard (2013), Section 5.10. `IsRatRecon` uses the symmetric bounds
  `|num| < √(m/2)` and `den ≤ √(m/2)`. With these bounds a residue has at most one
  reconstruction (if `a/b` and `a'/b'` both qualify, then `m` divides `ab' - a'b`, whose
  absolute value is less than `m`), and every rational number is reconstructed from its residue
  modulo every sufficiently large power of a prime that does not divide its denominator. The
  latter is shown in the proof of `system_complete` (`Hensel.lean`), a step of the proof of
  Theorem 42.
-/

namespace MatrixCertificates

open MvPolynomial

variable {σ : Type*} {κ : Type*}

/-- `a` is a common zero of the system `h` modulo `m`. -/
def IsZeroMod (h : κ → MvPolynomial σ ℤ) (m : ℕ) (a : σ → ℤ) : Prop :=
  ∀ k, (m : ℤ) ∣ eval a (h k)

/-- One Hensel lifting step (Section 5.2, before Algorithm 2): `a'` is a lift of `a` from the
modulus `M` to the modulus `M ^ 2`, that is, `a' = a + M b` for some `b ∈ ℤ^σ` and `a'` is a zero
of the system modulo `M ^ 2`. Here the argument `M` is the modulus itself; in the notation of
Algorithm 2 it is `p ^ M`. -/
def IsLift (h : κ → MvPolynomial σ ℤ) (M : ℕ) (a a' : σ → ℤ) : Prop :=
  (∃ b : σ → ℤ, a' = a + (M : ℤ) • b) ∧ IsZeroMod h (M ^ 2) a'

/-- A zero modulo `p` followed by `N` Hensel lifting steps (Algorithm 3, lines 2 and 3): `c 0`
is a zero modulo `p`, and `c (j + 1)` is a lift of `c j` from the modulus `p ^ (2 ^ j)` to the
modulus `p ^ (2 ^ (j + 1))`. -/
def IsHenselChain (h : κ → MvPolynomial σ ℤ) (p N : ℕ) (c : ℕ → σ → ℤ) : Prop :=
  IsZeroMod h p (c 0) ∧ ∀ j < N, IsLift h (p ^ 2 ^ j) (c j) (c (j + 1))

/-- Rational reconstruction (von zur Gathen and Gerhard (2013), Section 5.10; Algorithm 3,
line 4): `q = a / b` (in lowest terms, `b > 0`) is the rational reconstruction of the residue
`r` modulo `m` if `|a| < √(m/2)`, `b ≤ √(m/2)` and `a ≡ r b (mod m)`. -/
def IsRatRecon (m : ℕ) (r : ℤ) (q : ℚ) : Prop :=
  2 * q.num ^ 2 < (m : ℤ) ∧ 2 * (q.den : ℤ) ^ 2 ≤ (m : ℤ) ∧ (m : ℤ) ∣ q.num - r * (q.den : ℤ)

/-- `b` is a common zero of the system `h` over `ℚ`. -/
def IsRatZero (h : κ → MvPolynomial σ ℤ) (b : σ → ℚ) : Prop :=
  ∀ k, aeval b (h k) = 0

/-- A successful run of Algorithm 3, lines 2 to 9, with the prime `p` and `N` lifting steps
that returns `b`: a zero modulo `p`, a chain of `N` Hensel lifts of it, the rational
reconstruction `b` of the last lift (coordinatewise), and the final verification that `b` is a
zero over `ℚ`. It is used in the statement of Theorem 42 (`thm_completeness`). -/
def AlgOutput (h : κ → MvPolynomial σ ℤ) (p N : ℕ) (b : σ → ℚ) : Prop :=
  ∃ c : ℕ → σ → ℤ, IsHenselChain h p N c ∧
    (∀ x, IsRatRecon (p ^ 2 ^ N) (c N x) (b x)) ∧ IsRatZero h b

end MatrixCertificates
