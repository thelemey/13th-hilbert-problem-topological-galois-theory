import Septic.FormsExt
import Septic.Invariants

/-! Записка 41, §§1 и 11. Полилинейность формы над полем констант.
Из формул для трёх строк получаем равенства в пространстве трёхформ. -/
namespace Septic
open Function Invariants
open scoped KaehlerDifferential

variable {k M : Type} [Field k] [Field M] [Algebra k M]

noncomputable def wedgeAlt (k M : Type) [Field k] [Field M] [Algebra k M] (n : ℕ) :
    M [⋀^Fin n]→ₗ[k] Forms k M n where
  toFun := wedge k
  map_update_add' v i a b := by
    simp only [wedge,comp_update,map_add,AlternatingMap.map_update_add]
  map_update_smul' v i c a := by
    simp only [wedge,comp_update,Derivation.map_smul]
    rw [← IsScalarTower.algebraMap_smul M c (KaehlerDifferential.D k M a),
      AlternatingMap.map_update_smul,IsScalarTower.algebraMap_smul]
  map_eq_zero_of_eq' v i j he hn :=
    (exteriorPower.ιMulti M _).map_eq_zero_of_eq _ (congrArg (KaehlerDifferential.D k M) he) hn

theorem formEval_three (d : Fin 3 → Derivation k M M) (x y z : M) :
    formEval d (wedge k ![x,y,z]) =
      det3 (fun i => d i x) (fun i => d i y) (fun i => d i z) := by
  rw [formEval_wedge,det3,Matrix.det_fin_three,Matrix.det_fin_three]
  rfl

variable [CharZero M] (ht : Algebra.trdeg k M = 3)

include ht

theorem eval_ext_three {w v : Forms k M 3}
    (h : ∀ d : Fin 3 → Derivation k M M, formEval d w = formEval d v) : w = v := by
  obtain ⟨x,hx⟩ := finite_coordinates (n := 3) (by simpa using ht : Algebra.trdeg k M = ↑(3 : ℕ))
  obtain ⟨d,hd⟩ := coordinates_of_independent hx.1
  rw [← top_form_coordinates hx hd w,h d,top_form_coordinates hx hd v]

theorem wedge_shift (x y z h : M) :
    wedge k ![x+h,y+h,z+h] = wedge k ![x,y,z] + wedge k ![h,y-x,z-x] := by
  apply eval_ext_three ht
  intro d
  simp only [map_add,formEval_three,map_sub]
  exact Invariants.shift (fun i => d i x) (fun i => d i y) (fun i => d i z) (fun i => d i h)

theorem wedge_center (x y z m : M) :
    wedge k ![x-m,y-m,z-m] = wedge k ![x,y,z] - wedge k ![m,y,z] -
      wedge k ![x,m,z] - wedge k ![x,y,m] := by
  apply eval_ext_three ht
  intro d
  simp only [map_sub,formEval_three]
  exact Invariants.center (fun i => d i x) (fun i => d i y) (fun i => d i z) (fun i => d i m)

end Septic
