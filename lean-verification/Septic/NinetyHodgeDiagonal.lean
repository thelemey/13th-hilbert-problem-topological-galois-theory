import Septic.NinetySpectrum
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.Separable

/-! Записка 52. §4. Базис из собственных строк для матрицы конечного порядка. -/
namespace Septic.Ninety
open Finset Matrix Module
open Equiv Equiv.Perm
namespace Hodge
variable {k : Type} [Field k] {s : k}

open Module.End Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem finite_diagonal [CharZero k] [IsAlgClosed k]
    (A : Matrix ι ι k) (hn : 0 < n) (ha : A^n = 1) :
    ∃ (C : Matrix ι ι k) (d : ι → k), C.det ≠ 0 ∧ C * A = diagonal d * C := by
  let T : Module.End k (ι → k) := A.transpose.toLin'
  have ht : T^n = 1 := by
    rw [show T = A.transpose.toLin' from rfl,← Matrix.toLin'_pow,← transpose_pow,ha]
    simp [Module.End.one_eq_id]
  have hs : T.IsSemisimple := by
    have hh : (X^n - 1 : k[X]).Separable :=
      X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hn.ne')
    exact isSemisimple_of_squarefree_aeval_eq_zero hh.squarefree (by simp [ht])
  let S := {v : ι → k | ∃ a : k, T v = a • v}
  have hh : ⊤ ≤ Submodule.span k S := by
    rw [← T.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro a
    rw [hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
    exact fun _ hx => Submodule.subset_span (show _ ∈ S from ⟨a,mem_eigenspace_iff.mp hx⟩)
  let b := Basis.ofSpan hh
  let e := b.indexEquiv (Pi.basisFun k ι)
  let v := b.reindex e
  have hv (i : ι) : v i ∈ S := by
    rw [show v = b.reindex e from rfl,Basis.reindex_apply]
    exact Basis.ofSpan_subset hh (Set.mem_range_self (f:=b) (e.symm i))
  choose d hd using (show ∀ i, ∃ a : k, T (v i) = a • v i from hv)
  let C : Matrix ι ι k := Matrix.of fun i => v i
  have hu : IsUnit C := Matrix.linearIndependent_rows_iff_isUnit.mp v.linearIndependent
  refine ⟨C,d,isUnit_iff_ne_zero.mp (C.isUnit_iff_isUnit_det.mp hu),?_⟩
  ext i j
  rw [Matrix.diagonal_mul]
  have hi := congrFun (hd i) j
  simpa only [T,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,transpose_apply,
    Pi.smul_apply,smul_eq_mul,C,Matrix.mul_apply,of_apply,mul_comm] using hi

end Hodge

end Septic.Ninety
