import Septic.CubicDescent
import Septic.SmallStage

/-! Записка 47. Разметка всех трёх корней получается допустимыми
шагами. Первый корень удовлетворяет кубике, второй квадратичному
уравнению, третий выражается линейно. -/
namespace Septic.Diagram
open IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E : IntermediateField k Ω}
    {x t : Label → Ω} {U W : Form Ω} {z : Row Ω}
open scoped IntermediateField

theorem CubicSet.tower [CharZero Ω] (h : CubicSet E z) (hi : Function.Injective z) :
    Tower E ((adjoin E (Set.range z)).restrictScalars k) := by
  obtain ⟨a,b,c,he⟩ := h
  have hr (i) := (he (z i)).mpr ⟨i,rfl⟩
  have hq (i) (hi0 : i ≠ 0) : z i ^ 2 + (a + z 0 : Ω)*z i +
      ((b : Ω) + a*z 0 + z 0^2) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne hi0))
    rw [mul_zero]
    linear_combination hr i - hr 0
  have hs : z 2 = -((a : Ω) + z 0 + z 1) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne (show (2 : Fin 3) ≠ 1 by decide)))
    linear_combination hq 2 (by decide) - hq 1 (by decide)
  let F := E⟮z 0⟯.restrictScalars k
  let G := F⟮z 1⟯.restrictScalars k
  have hf : Step E F := cubic_step a b c (hr 0)
  have hz : z 0 ∈ F := mem_adjoin_simple_self E _
  let u : F := ⟨(a : Ω)+z 0,F.add_mem (hf.le a.property) hz⟩
  let v : F := ⟨(b : Ω) + a*z 0 + z 0^2,F.add_mem (F.add_mem (hf.le b.property)
    (F.mul_mem (hf.le a.property) hz)) (by rw [sq]; exact F.mul_mem hz hz)⟩
  have hg : Step F G := quadratic_step u v (hq 1 (by decide))
  have hz1 : z 1 ∈ G := mem_adjoin_simple_self F _
  have hem := hf.le.trans hg.le
  let H := (adjoin E (Set.range z)).restrictScalars k
  have hH : E ≤ H := by unfold H; rw [restrictScalars_adjoin_eq_sup]; exact le_sup_left
  have hzm (i) : z i ∈ H := subset_adjoin E _ (Set.mem_range_self i)
  have eq : H = G := by
    apply le_antisymm
    · unfold H
      rw [restrictScalars_adjoin_eq_sup]
      refine sup_le hem (adjoin_le_iff.mpr ?_)
      rintro _ ⟨i,rfl⟩
      change z i ∈ G
      fin_cases i
      · exact hg.le hz
      · exact hz1
      · change z 2 ∈ G
        rw [hs]
        exact G.neg_mem (G.add_mem (G.add_mem (hem a.property) (hg.le hz)) hz1)
    · unfold G
      rw [restrictScalars_adjoin_eq_sup]
      refine sup_le ?_ (adjoin_simple_le_iff.mpr (hzm 1))
      unfold F
      rw [restrictScalars_adjoin_eq_sup]
      exact sup_le hH (adjoin_simple_le_iff.mpr (hzm 0))
  rw [show (adjoin E (Set.range z)).restrictScalars k = G from eq]
  exact ((Tower.refl (K := E)).snoc hf).snoc hg

end Septic.Diagram
