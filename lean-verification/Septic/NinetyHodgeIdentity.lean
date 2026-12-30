import Septic.NinetyHodgeVolume
import Septic.NinetyHodgeGram

/-! Записка 52. §4. Равенство между объёмом внешнего произведения и метрикой на всех парах аргументов. -/
namespace Septic.Ninety
open Finset Matrix Module
open scoped Classical TensorProduct
namespace Hodge
open exteriorPower
variable {k : Type} [Field k]

noncomputable def wedgeVolume (r : k) (v w : Exterior k) :=
  ∑ T : LabelSet 3,
    components k v (triLabels T 0) (triLabels T 1) (triLabels T 2) *
      (if triLabels T 2 < 6 then
        volumeAt r (triLabels T 0) (triLabels T 1) (triLabels T 2) w else 0)

theorem basic_axes (k : Type) [Field k] (T : LabelSet 3) :
    axisWedge k T = basicWedge k (triLabels T 0) (triLabels T 1) (triLabels T 2) := by
  rw [axisWedge,basicWedge]
  apply congrArg (ιMulti k 3)
  have he : ![triLabels T 0,triLabels T 1,triLabels T 2] = ⇑(triLabels T) := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  funext i
  simp only [Function.comp_apply,Ninety.axes,Pi.basisFun_apply,delta]

theorem inner_expansion (v w : Exterior k) :
    inner3 k v w = ∑ T : LabelSet 3,
      components k v (triLabels T 0) (triLabels T 1) (triLabels T 2) *
        inner3 k (axisWedge k T) w := by
  let f (T : LabelSet 3) := components k v (triLabels T 0) (triLabels T 1) (triLabels T 2)
  have hh : inner3 k v = ∑ T, f T • inner3 k (axisWedge k T) := by
    conv_lhs => rw [← rebuild_left v]
    exact apply_terms (inner3 k) f (axisWedge k)
  rw [hh,LinearMap.sum_apply]
  simp only [f,LinearMap.smul_apply,smul_eq_mul]

theorem star_identity [CharZero k] {u r : k} (hu : u^2 = -7) (hr : r^2 = 7)
    (v w : Exterior k) :
    wedgeVolume r v (hodge hu r w) = inner3 k v w := by
  rw [wedgeVolume,inner_expansion]
  apply sum_congr rfl
  intro T _
  have ht : StrictMono (triLabels T) := (T.val.orderEmbOfFin T.property).strictMono
  rw [basic_axes]
  by_cases hc : triLabels T 2 < 6
  · rw [if_pos hc,defining_identity hu hr _ _ _ _ (ht (by decide)) (ht (by decide)) hc]
  rw [if_neg hc,inner_formula]
  have he := (show ∀ x : Label, ¬x < 6 → x = 6 by decide) _ hc
  have ha : Alt (components k w) := (components_mem w).1
  rw [he,sub_self,alt_zero (ha.2 (triLabels T 0) 6 6),
    alt_zero (ha.2 (triLabels T 1) 6 6),zero_add,sub_zero]

end Hodge

end Septic.Ninety
