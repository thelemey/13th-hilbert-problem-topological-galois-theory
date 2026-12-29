import Septic.NinetyAlternating

/-! Записка 52. Формула Коши — Бине для миноров третьего порядка. Матричная внешняя степень. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical
variable {k : Type} [Field k]

noncomputable def minor3 (A : Matrix Label Label k) : Matrix (LabelSet 3) (LabelSet 3) k :=
  of fun S T => triCoord k T (fun i => A (triLabels S i))

theorem minor3_one : minor3 (1 : Matrix Label Label k) = 1 := by
  ext S T
  have he : (fun i => (1 : Matrix Label Label k) (triLabels S i)) = axes k S := by
    funext i j
    simp [axes,Pi.basisFun_apply,Pi.single_apply,one_apply,eq_comm]
  rw [minor3,of_apply,he,triCoord_axes,one_apply]

noncomputable def rowAction (A : Matrix Label Label k) : (Label → k) →ₗ[k] (Label → k) where
  toFun x := x ᵥ* A
  map_add' := add_vecMul A
  map_smul' c x := smul_vecMul c x A

theorem rowAction_axes (A : Matrix Label Label k) (S : LabelSet 3) (i : Fin 3) :
    rowAction A (axes k S i) = A (triLabels S i) := by
  simp only [Function.comp_apply,axes,Pi.basisFun_apply]
  exact single_one_vecMul (triLabels S i) A

theorem minor3_mul (A B : Matrix Label Label k) : minor3 (A*B) = minor3 A * minor3 B := by
  ext S T
  have h := triform_expansion ((triCoord k T).compLinearMap (rowAction B))
    (fun i => A (triLabels S i))
  simp only [AlternatingMap.compLinearMap_apply,rowAction_axes] at h
  exact h

noncomputable def thirdPower (k : Type) [Field k] :
    Matrix Label Label k →* Matrix (LabelSet 3) (LabelSet 3) k where
  toFun := minor3
  map_one' := minor3_one
  map_mul' := minor3_mul

theorem minor3_ne {C : Matrix Label Label k} (hc : C.det ≠ 0) : (minor3 C).det ≠ 0 := by
  have h : (minor3 C).det * (minor3 C⁻¹).det = 1 := by
    rw [← det_mul,← minor3_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc),minor3_one,det_one]
  exact left_ne_zero_of_mul_eq_one h

end Septic.Ninety
