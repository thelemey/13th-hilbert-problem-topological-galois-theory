import Septic.FrameMark
import Septic.RowScale

/-! Записка 50. После маркировки критических точек сопряжение умножает каждую строку на скаляр. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

theorem scale_rows (hb : (transition G B).b = 0) (hc : (transition G B).c = 0) :
    ∃ p q, RowScales G B p q := by
  let T := transition G B
  have ha : T.a ≠ 0 := fun h => T.det (by change T.b = 0 at hb;rw [h,hb];ring)
  have he : T.e ≠ 0 := fun h => T.det (by change T.b = 0 at hb;rw [h,hb];ring)
  refine ⟨_,_,div_ne_zero ha B.det,div_ne_zero he B.det,?_,?_,?_,?_⟩ <;>
    rw [div_mul_eq_mul_div,eq_div_iff B.det] <;> simp only [T,transition] at hb hc ⊢
  · linear_combination B.c*hb
  · linear_combination B.e*hb
  · linear_combination B.a*hc
  · linear_combination B.b*hc

theorem conjugate_ratio (σ : M ≃ₐ[D] M) (B : Frame M) :
    rowRatio (conjugateFrame σ B) = σ (rowRatio B) := by
  have hh (a b : M) : leadEntry (σ a) (σ b) = σ (leadEntry a b) := by
    by_cases ha : a = 0 <;> simp [leadEntry,ha]
  simp only [rowRatio,conjugateFrame,hh,map_div₀]

theorem marked_rows [CharZero M] {i : Fin 3} (σ : M ≃ₐ[D] M)
    (hj : coordinates K (branchQuad B) ≤ D) (hi : branchQuad B i ≠ 0)
    (hm : marking B i ∈ D) : ∃ p q, RowScales (conjugateFrame σ B) B p q := by
  obtain ⟨l,hl,he⟩ := coordinates_scale σ hj
  have hs : SameCritical (conjugateFrame σ B) B :=
    ⟨l,hl,fun j => (conjugate_quad σ B j).trans (he j)⟩
  have hh : marking (conjugateFrame σ B) i = marking B i := by
    refine Eq.trans ?_ (show σ (marking B i) = marking B i from σ.commutes (⟨_,hm⟩ : D))
    rw [marking,marking,conjugate_quad]
    simp [detB,conjugateFrame]
  obtain ⟨hb,hc⟩ := axes_marked hi hs hh
  exact scale_rows hb hc

theorem frame_recovered [CharZero M] [IsAlgClosed M] {i : Fin 3}
    (hj : coordinates K (branchQuad B) ≤ D) (hi : branchQuad B i ≠ 0)
    (hm : marking B i ∈ D) (hr : rowRatio B ∈ D) : coordinates K (entries B) ≤ D := by
  apply coordinates_le_of_scale ((base_coordinates K _).trans hj)
  intro σ
  obtain ⟨p,q,h⟩ := marked_rows σ hj hi hm
  have he := h.ratio
  rw [conjugate_ratio,show σ (rowRatio B) = rowRatio B from σ.commutes (⟨_,hr⟩ : D)] at he
  obtain ⟨hp,hq,ha,hb,hc,hd⟩ := h
  have hpq : p = q := (div_eq_one_iff_eq hq).mp
    (mul_right_cancel₀ (ratio_nonzero B) (he.symm.trans (one_mul _).symm))
  subst q
  refine ⟨p,hp,fun j => ?_⟩
  fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

end Septic.Descent
