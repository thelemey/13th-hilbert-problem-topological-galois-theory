import Septic.CubicGaps
import Septic.CubicRamification

/-! Записка 47. Формула Римана–Гурвица и четыре места ветвления
дают нижнюю оценку рода. Вместе с полярными порядками это даёт род 1. -/
namespace Septic.Diagram
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {s a b c : F} {v : Valuation M ℤᵐ⁰}

theorem CubicCover.genus [CharZero M] [IsAlgClosed F] (h : CubicCover x y s a b c)
    (hc : CurveField F M) (hb : Module.finrank F⟮x⟯ M ≤ 2) : gapGenus F M = 1 := by
  classical
  obtain ⟨d,hd⟩ := hc.derivation
  obtain ⟨v,hv,hx,_⟩ := h.single hc hb
  have hp : placeOrder v x < 0 := by rw [hx.2.1]; norm_num
  have hv1 : ramificationTerm d x v = 1 := by
    rw [hc.pole_term hv hd hp,poleOrder,hx.2.1]
    norm_num
  obtain ⟨r,hr,hr1⟩ := h.ramifies hc hd
  obtain ⟨t,ht,ht1⟩ := h.rotate.ramifies hc hd
  obtain ⟨u,hu,hu1⟩ := h.rotate.rotate.ramifies hc hd
  have hv' {w : Valuation M ℤᵐ⁰} {z : F} (hw : AboveValue F x z w) : v ≠ w := by
    rintro rfl
    exact (order_nonneg _ hw.integral).not_gt hp
  have hs : ∀ w ∈ ({v,r,t,u} : Finset _), CurvePlace F w := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact hv
    · exact hr.1
    · exact ht.1
    · exact hu.1
  have he := hc.ramification_le hd h.parameter hs
  rw [sum_insert (by simp [hv' hr,hv' ht,hv' hu]),
    sum_insert (by simp [hr.different ht h.ab,hr.different hu h.ac]),
    sum_insert (by simp [ht.different hu h.bc]),sum_singleton] at he
  have := hc.canonical_le hd
  have := h.genus_le hc hb
  omega

end Septic.Diagram
