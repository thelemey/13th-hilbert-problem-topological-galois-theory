import Septic.HasseBranchWedgeBasis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Записка 55. §4. Базисы всех внешних степеней при обратимом переходе между свободными модулями. -/
namespace Septic.HasseWitt
open Finset Module
open scoped Classical
variable {R : Type} [CommRing R] {ι : Type} [LinearOrder ι] [Fintype ι] {r : ℕ}

namespace Branch

open Matrix

noncomputable def changeExt (r : ℕ) (e : (ι → R) ≃ₗ[R] (ι → R)) : Ext R ι r ≃ₗ[R] Ext R ι r where
  __ := exteriorPower.map r e.toLinearMap
  invFun := exteriorPower.map r e.symm.toLinearMap
  left_inv x := by
    change (exteriorPower.map r e.symm.toLinearMap ∘ₗ exteriorPower.map r e.toLinearMap) x = x
    rw [← exteriorPower.map_comp,show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id from LinearMap.ext e.symm_apply_apply,
      exteriorPower.map_id,LinearMap.id_apply]
  right_inv x := by
    change (exteriorPower.map r e.toLinearMap ∘ₗ exteriorPower.map r e.symm.toLinearMap) x = x
    rw [← exteriorPower.map_comp,show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id from LinearMap.ext e.apply_symm_apply,
      exteriorPower.map_id,LinearMap.id_apply]

noncomputable def columnsIso {A : Matrix ι ι R} (ha : IsUnit A.det) :
    (ι → R) ≃ₗ[R] (ι → R) := A.toLinearEquiv (Pi.basisFun R ι) ha

theorem col_apply {A : Matrix ι ι R} (ha : IsUnit A.det) (i : ι) :
    columnsIso ha (Pi.basisFun R ι i) = fun j => A j i := by
  rw [columnsIso,toLinearEquiv_apply,Matrix.toLin_eq_toLin',Matrix.toLin'_apply,
    Pi.basisFun_apply,Matrix.mulVec_single_one]
  rfl

noncomputable def wedgeIso {A : Matrix ι ι R} (ha : IsUnit A.det) (r : ℕ) :
    (Subsets ι r → R) ≃ₗ[R] Ext R ι r :=
  (coordinates R ι r).symm.trans (changeExt r (columnsIso ha))

theorem wedge_basis {A : Matrix ι ι R} (ha : IsUnit A.det) (I : Subsets ι r) :
    wedgeIso ha r (Pi.basisFun R (Subsets ι r) I) =
      exteriorPower.ιMulti R r (fun i j => A j (select I i)) := by
  have he : (coordinates R ι r).symm (Pi.basisFun R (Subsets ι r) I) = standardWedge R I := by
    apply (coordinates R ι r).symm_apply_eq.mpr
    funext J
    change _ = minor R J (standardWedge R I)
    simp [minor_standard,Pi.single_apply]
  rw [wedgeIso,LinearEquiv.trans_apply,he]
  change exteriorPower.map r (columnsIso ha).toLinearMap (standardWedge R I) = _
  rw [standardWedge,exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  exact col_apply ha (select I i)


theorem wedge_basis_exists [D : DecidableEq ι] {A : Matrix ι ι R}
    (ha : IsUnit A.det) (r : ℕ) :
    ∃ e : (Subsets ι r → R) ≃ₗ[R] Ext R ι r, ∀ I, e (Pi.basisFun R _ I) =
      exteriorPower.ιMulti R r (fun i j => A j (select I i)) := by
  have he : D = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  subst D
  exact ⟨wedgeIso ha r,wedge_basis ha⟩

end Branch

end Septic.HasseWitt
