import MatrixCertificates.Defs
import MatrixCertificates.Quiver
import MatrixCertificates.Soundness
import MatrixCertificates.Basics
import MatrixCertificates.ModuleFinite
import MatrixCertificates.Skew
import MatrixCertificates.Lie
import MatrixCertificates.Commutative
import MatrixCertificates.FieldExt
import MatrixCertificates.Certifiable
import MatrixCertificates.Decidable
import MatrixCertificates.Paths
import MatrixCertificates.MostGeneral
import MatrixCertificates.AlgModel
import MatrixCertificates.Hensel
import MatrixCertificates.Ansatz
import MatrixCertificates.Completeness

/-!
# Axiom check

Lean's kernel checks every proof relative to the axioms that the proof uses. This file checks
that every declaration of this project depends on no axioms other than the three standard axioms
of Lean and Mathlib, namely `propext`, `Classical.choice` and `Quot.sound`. In particular, no
declaration depends on `sorryAx` (an unfinished proof) or on an axiom introduced by
`native_decide` (a proof that trusts the compiler).

The check is the command `#assert_standard_axioms` at the end of this file. It is an error if a
declaration depends on another axiom, so the project does not build in that case. The file is
imported by `MatrixCertificates.lean` and is therefore part of `lake build`.

To see the axioms of a single result, add a line such as
`#print axioms MatrixCertificates.thm_completeness` at the end of this file.

## Notes

* The results of the literature that the project uses without formalizing them are not axioms.
  They are hypotheses of the theorems that use them: `AnaninTheorem K`,
  `HarishChandraTheorem K` and `EisenbudHochsterFormula C n` are definitions of propositions,
  and a theorem such as `thm_pi` has an argument of type `AnaninTheorem K`. Such a theorem
  passes this check; what it proves is the implication.
-/

open Lean Elab Command

namespace MatrixCertificates

/-- The axioms that the declarations of this project may depend on. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/--
`#assert_standard_axioms` fails unless every declaration of this project depends on no axioms
other than `propext`, `Classical.choice` and `Quot.sound`.

The declarations of the project are the constants of the imported modules whose names start with
`MatrixCertificates`, including the auxiliary declarations that Lean generates. The axioms of a
declaration are computed by `Lean.collectAxioms`, the function behind `#print axioms`.
-/
elab "#assert_standard_axioms" : command => do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let names := env.constants.map₁.fold (init := #[]) fun acc name _ =>
    match env.getModuleIdxFor? name with
    | some idx =>
      if (`MatrixCertificates).isPrefixOf moduleNames[idx.toNat]! then acc.push name else acc
    | none => acc
  if names.isEmpty then
    throwError "no declarations of the project found"
  for name in names do
    for a in ← collectAxioms name do
      unless standardAxioms.contains a do
        throwError "'{name}' depends on the axiom '{a}'"
  logInfo m!"All {names.size} declarations of the project depend on no axioms other than \
    propext, Classical.choice and Quot.sound."

end MatrixCertificates

#assert_standard_axioms
