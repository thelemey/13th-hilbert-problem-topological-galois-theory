import Septic.ModelGenus
import Septic.DivisorBound

/-! Записка 49, §7. Полюсы прямых и дроби (y+b)/(x−a) на короткой модели. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm Cubic
variable {o w : Place F M} {a b : F}

structure Chart (p : F) (x y : M) (o : Place F M) : Prop extends ModelField p x y where
  xPole : SinglePole F o.val 2 x
  yPole : SinglePole F o.val 3 y

theorem ModelField.chart [IsAlgClosed F] [CharZero M] (h : ModelField p x y) :
    ∃ o : Place F M, Chart p x y o := by
  obtain ⟨v,hv,hx,hy⟩ := h.infinity
  exact ⟨⟨v,hv⟩,h,hx,hy⟩

theorem shift_pole {n : ℕ} (h : SinglePole F o.val n x) (hn : 0 < n) (a : F) :
    SinglePole F o.val n (x-algebraMap F M a) := by
  have hh : o.val (algebraMap F M a) < o.val x :=
    (o.property.2 a).trans_lt ((order_neg _ h.1).mp (by rw [h.2.1]; omega))
  refine ⟨sub_ne_zero.mpr (fun he => hh.ne (congrArg o.val he.symm)),?_,
    fun w hw he => w.map_sub_le (h.2.2 w hw he) (hw.2 _)⟩
  rw [placeOrder,o.val.map_sub_eq_of_lt_left hh]
  exact h.2.1

namespace Chart
variable (h : Chart p x y o)
include h

theorem shiftX (a : F) : SinglePole F o.val 2 (x-algebraMap F M a) :=
  shift_pole h.xPole (by decide) a

theorem shiftY (a : F) : SinglePole F o.val 3 (y+algebraMap F M a) := by
  simpa only [map_neg,sub_neg_eq_add] using shift_pole h.yPole (by decide) (-a)

theorem line (s t : F) :
    SinglePole F o.val 3 (y-(algebraMap F M s*x+algebraMap F M t)) := by
  have hx : 1 < o.val x := (order_neg _ h.xPole.1).mp (by rw [h.xPole.2.1];norm_num)
  have hy : o.val x < o.val y := by
    rw [← WithZero.log_lt_log (val_ne_zero _ h.xPole.1) (val_ne_zero _ h.yPole.1)]
    have he := h.xPole.2.1
    have he' := h.yPole.2.1
    unfold placeOrder at he he'
    omega
  have hu : o.val (algebraMap F M s*x+algebraMap F M t) < o.val y :=
    (o.val.map_add_le (val_mul_bound (o.property.2 _) le_rfl) ((o.property.2 t).trans hx.le)).trans_lt hy
  refine ⟨sub_ne_zero.mpr (fun he => hu.ne (congrArg o.val he.symm)),?_,?_⟩
  · rw [placeOrder,o.val.map_sub_eq_of_lt_left hu]
    exact h.yPole.2.1
  intro w hw he
  exact w.map_sub_le (h.yPole.2.2 w hw he) (w.map_add_le
    (val_mul_bound (hw.2 _) (h.xPole.2.2 w hw he)) (hw.2 _))

theorem second_pole [IsAlgClosed F] [CharZero F] [CharZero M] (a b : F) :
    ∃ w : Place F M, w ≠ o ∧ 1 < w.val ((y+algebraMap F M b)/(x-algebraMap F M a)) := by
  by_contra! hh
  have hg := h.toModelField.genus
  have hx := h.shiftX a
  have hy := h.shiftY b
  apply no_simple_pole h.toModelField.quadratic.1 (by omega) o.property
    (x := (y+algebraMap F M b)/(x-algebraMap F M a))
  refine ⟨div_ne_zero hy.1 hx.1,?_,fun w hw hn => hh ⟨w,hw⟩ (fun he => hn (congrArg Subtype.val he))⟩
  rw [order_div _ hy.1 hx.1,hy.2.1,hx.2.1]
  norm_num

end Chart

end Septic.Pic
