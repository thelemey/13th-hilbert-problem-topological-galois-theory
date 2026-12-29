import Septic.HasseEvaluate

/-! Записка 55. §3. Кососимметрические матрицы как двойственные пространства ко второй и четвёртой внешним степеням. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

noncomputable def dualize (k : Type) [Field k] (four : Bool) :
    Skew k →ₗ[k] Dual k (Exterior k four) where
  toFun W := exteriorPower.alternatingMapLinearEquiv
    ((contraction W.val four).compLinearMap (augmentation k).subtype)
  map_add' W Z := by
    rw [← map_add]
    congr 1
    apply AlternatingMap.ext
    intro v
    simp only [AlternatingMap.compLinearMap_apply,AlternatingMap.add_apply,
      contraction_apply,Submodule.coe_add,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c W := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    apply AlternatingMap.ext
    intro v
    simp only [AlternatingMap.compLinearMap_apply,AlternatingMap.smul_apply,
      contraction_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

theorem dualize_apply (W : Skew k) (v : Positions four → U k) :
    dualize k four W (exteriorPower.ιMulti k _ v) =
      contraction W.val four (fun a => (v a).val) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

variable [CharP k 17] {z : Label → k}

theorem dualize_wedge (W : Skew k) (v : Positions four → Label → k) :
    dualize k four W (wedge v) = contraction W.val four v := by
  have hc : IgnoresConstants (contraction W.val four) := by
    cases four
    · exact direct_constants (balanced W)
    exact complement_constants _
  rw [wedge,dualize_apply]
  have he (a : Positions four) : (center k (v a)).val =
      fun i => -((∑ j, v a j) / 7) + v a i := by
    funext i
    change v a i - _ = _
    rw [sub_eq_add_neg,add_comm]
  simp only [he]
  exact hc _ _

theorem dualize_injective : Function.Injective (dualize k four) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro W he
  apply contract_zero (four:=four)
  apply AlternatingMap.ext
  intro v
  rw [← dualize_wedge,he,LinearMap.zero_apply,AlternatingMap.zero_apply]

theorem evaluation_bijective (hz : Function.Injective z) (four : Bool) :
    Function.Bijective ((evaluate z four).comp (dualize k four)) := by
  have hi := (eval_injective hz (four:=four)).comp dualize_injective
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [dimension,finrank_pi,Cycles.partAt_card])).mp hi⟩

noncomputable def duality (k : Type) [Field k] [CharP k 17] (four : Bool) :
    Skew k ≃ₗ[k] Dual k (Exterior k four) :=
  LinearEquiv.ofBijective (dualize k four) ⟨dualize_injective,by
    intro F
    obtain ⟨W,hw⟩ := (evaluation_bijective (labels_inj k) four).2 (evaluate (labels k) four F)
    exact ⟨W,eval_injective (labels_inj k) hw⟩⟩

noncomputable def coordinates (hz : Function.Injective z) (four : Bool) :
    Dual k (Exterior k four) ≃ₗ[k] (Parts four → k) :=
  LinearEquiv.ofBijective (evaluate z four) ⟨eval_injective hz,by
    intro x
    obtain ⟨W,hw⟩ := (evaluation_bijective hz four).2 x
    exact ⟨dualize k four W,hw⟩⟩


end Wedges

end Septic.HasseWitt
