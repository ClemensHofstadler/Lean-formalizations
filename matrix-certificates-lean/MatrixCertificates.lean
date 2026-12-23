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
import MatrixCertificates.Axioms

/-!
# Lean formalization of "On Matrix Zeros and Matrix Certificates of Polynomial Ideals"

This file imports all files of the project. The file `README.md` says where the results of the
paper are found, which results of the literature are assumed, and how the Lean statements relate
to the statements of the paper. The last import, `MatrixCertificates.Axioms`, checks that no
declaration of the project depends on an axiom other than the three standard ones.
-/
