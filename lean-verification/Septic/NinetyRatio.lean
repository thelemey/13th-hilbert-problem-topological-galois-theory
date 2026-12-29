import Septic.NinetyValue
import Septic.ExhaustPoles

/-! Записка 52. В бесконечности отношения корней принимают значения среди корней седьмой степени из единицы. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}

theorem have_pole [IsAlgClosed k] [CharZero M] (h : CurveField k M) (hx : Transcendental k x) :
    ∃ w : Place k M, 1 < w.val x := by
  obtain ⟨v,hv,ho⟩ := h.pole_exists hx
  exact ⟨⟨v,hv⟩,lt_of_not_ge fun he => ho.not_ge (order_nonneg _ he)⟩

theorem ratio_value [IsAlgClosed k] (h : CurveField k M)
    (hx : 1 < w.val x) (he : f (algebraMap k M l) y = f (algebraMap k M l) x) :
    ∃ u : k, Value w (y / x) u ∧ u^7 = 1 := by
  have hn : x ≠ 0 := by rintro rfl; simp at hx
  have hy : 1 < w.val y := by
    by_contra! hh
    have hu := val_regular w.property hh l
    rw [he,val_pole w.property hx,map_pow] at hu
    exact (one_lt_pow₀ hx (by decide : (7:ℕ) ≠ 0)).not_ge hu
  have hm : y ≠ 0 := by rintro rfl; simp at hy
  have hh := congrArg w.val he
  rw [val_pole w.property hy,val_pole w.property hx,map_pow,map_pow] at hh
  have ht : w.val (y / x) ≤ 1 := by
    rw [map_div₀]
    apply (div_le_one₀ (one_pos.trans hx)).mpr
    exact le_of_not_gt fun hg => (pow_lt_pow_left₀ hg (WithZero.zero_le _) (by decide : (7:ℕ) ≠ 0)).ne hh.symm
  obtain ⟨u,hu⟩ := value_exists h ht
  refine ⟨u,hu,?_⟩
  have hr := vmul (vpow hu 7) (at_pole hy l)
  rw [mul_one,he,div_pow,show y^7/x^7 * (f (algebraMap k M l) x/y^7) =
    f (algebraMap k M l) x/x^7 by field_simp] at hr
  exact unique hr (at_pole hx l)

end Septic.Ninety
