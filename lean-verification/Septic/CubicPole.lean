import Septic.CubicOrders

/-! Записка 47. Сумма полярных кратностей не превосходит двух.
Из чётности следует единственность полюса с порядками 2 и 3. -/
namespace Septic.Diagram
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {s a b c : F} {v : Valuation M ℤᵐ⁰}

variable [CharZero M] [IsAlgClosed F] (h : CubicCover x y s a b c)
    (hc : CurveField F M) (hb : Module.finrank F⟮x⟯ M ≤ 2)
include h hc hb

theorem CubicCover.single :
    ∃ v, CurvePlace F v ∧ SinglePole F v 2 x ∧ SinglePole F v 3 y := by
  letI := finite_parameter hc.fg hc.trdeg h.parameter
  obtain ⟨S,hs,he⟩ := pole_divisor h.parameter this
  have hn : 0 < Module.finrank F⟮x⟯ M := Module.finrank_pos
  have hl : ∑ v ∈ S, placeOrder v x ≤ ∑ _v ∈ S, (-2:ℤ) := by
    refine sum_le_sum (fun v hv => ?_)
    obtain ⟨hm,ho⟩ := (hs v).mp hv
    exact (h.pole hm ho).2
  rw [sum_const,nsmul_eq_mul] at hl
  have hpos : 0 < S.card := by
    by_contra! hle
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hle),sum_empty] at he
    omega
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  obtain ⟨hv,hp⟩ := (hs v).mp (mem_singleton_self v)
  have ho := h.pole hv hp
  rw [sum_singleton] at he
  have hu (w) (hw : CurvePlace F w) (hne : w ≠ v) : w x ≤ 1 := by
    by_contra! hp'
    exact hne (mem_singleton.mp ((hs w).mpr ⟨hw,order_of_pole w hp'⟩))
  exact ⟨v,hv,⟨h.parameter_ne,by omega,hu⟩,
    h.nonzero,by omega,fun w hw he => h.regular hw (hu w hw he)⟩

end Septic.Diagram
