import Septic.ShortChart

/-! Записка 49, §7. Второй полюс определяет место с обеими предписанными координатами. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm Cubic
variable {o w : Place F M} {a b : F}

structure Center (x y : M) (o w : Place F M) (a b : F) : Prop where
  finite : w ≠ o
  fst : w.val (x-algebraMap F M a) < 1
  snd : w.val (y-algebraMap F M b) < 1
  strict : w.val (x-algebraMap F M a) < w.val (y+algebraMap F M b)

theorem residue_unique {u : M} (ha : w.val (u-algebraMap F M a) < 1)
    (hb : w.val (u-algebraMap F M b) < 1) : a = b := by
  by_contra hn
  have hh := w.val.map_sub_lt hb ha
  rw [sub_sub_sub_cancel_left,← map_sub] at hh
  have hu := val_one_of_order ((map_ne_zero_iff _ (algebraMap F M).injective).mpr
    (sub_ne_zero.mpr hn)) (w.property.constant_order _)
  exact hh.ne hu

theorem Center.unique {c d : F} (h : Center x y o w a b) (h' : Center x y o w c d) :
    a = c ∧ b = d := ⟨residue_unique h.fst h'.fst,residue_unique h.snd h'.snd⟩

theorem Chart.center [IsAlgClosed F] [CharZero F] [CharZero M]
    (h : Chart p x y o) (ha : OnModel p a b) : ∃ w : Place F M, Center x y o w a b := by
  obtain ⟨w,hw,hf⟩ := h.second_pole a b
  have hn : w.val ≠ o.val := fun he => hw (Subtype.ext he)
  have he := (h.shiftX a).1
  have hs : w.val (x-algebraMap F M a) < w.val (y+algebraMap F M b) := by
    rw [w.val.map_div,lt_div_iff₀ (lt_of_le_of_ne zero_le' (val_ne_zero _ he).symm),one_mul] at hf
    exact hf
  refine ⟨w,hw,hs.trans_le ((h.shiftY b).2.2 _ w.property hn),?_,hs⟩
  let j := algebraMap F M
  have ha' := congrArg j (show b^2 = a^3+3*(p/(1728-p))*a+2*(p/(1728-p)) from ha)
  simp only [map_pow,map_add,map_mul,map_ofNat] at ha'
  have hid : (y-j b)*((y+j b)/(x-j a)) = x^2+x*j a+(j a)^2+3*j (p/(1728-p)) := by
    rw [← mul_div_assoc,div_eq_iff he]
    linear_combination h.toModelField.equation - ha'
  have hx : x ∈ w.val.valuationSubring := h.xPole.2.2 _ w.property hn
  have ha₀ : j a ∈ w.val.valuationSubring := w.property.2 _
  have hu : j (p/(1728-p)) ∈ w.val.valuationSubring := w.property.2 _
  have hl : w.val ((y-j b)*((y+j b)/(x-j a))) ≤ 1 := by
    rw [hid]
    change _ ∈ w.val.valuationSubring
    exact add_mem (add_mem (add_mem (pow_mem hx _) (mul_mem hx ha₀))
      (pow_mem ha₀ _)) (mul_mem (by norm_num) hu)
  rw [map_mul] at hl
  by_contra! hle
  exact hf.not_ge ((le_mul_of_one_le_left zero_le' hle).trans hl)

end Septic.Pic
