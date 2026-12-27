import Septic.RamificationDegree
import Septic.CurveGenus

/-! Записка 45. Оценка ветвления на семи слоях выведена
из степени канонического дивизора без дополнительных предположений
о ветвлении или о поведении полюсов. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : IntermediateField k M}
    {y t : Label → M} {p q s : M} {g : ℕ} {S : Finset (Valuation M ℤᵐ⁰)}
    [CharZero M] [IsAlgClosed D] {d : Derivation D M M}

theorem CurveField.seven_local (h : CurveField D M) {v : Valuation M ℤᵐ⁰}
    (hv : CurvePlace D v) (hd : d ≠ 0) (hp : Transcendental D p)
    (ht : ∀ i, t i ∈ D) (hi : Function.Injective t) (hn : ∀ i, t i-p ≠ 0) :
    ((∑ i, (fiberMult v p (t i)-1) : ℕ) : ℤ) ≤ ramificationTerm d p v := by
  have hc : ∀ a ∈ D, a ∈ v.valuationSubring := fun a ha => hv.2 ⟨a,ha⟩
  obtain ⟨i,he⟩ := (constant_sep hc ht hi).support hn
  rw [sum_eq_single i]
  · by_cases ho : 0 < fiberMult v p (t i)
    · have hh := h.finite_term hv hd (a := (⟨t i,ht i⟩ : D)) ho
      change ramificationTerm d p v = (fiberMult v p (t i) : ℤ) - 1 at hh
      omega
    · have hh := h.ramification_nonneg hv hd hp
      omega
  · intro j _ hj
    rw [he j hj]; rfl
  · simp

theorem CurveField.seven_bound (h : CurveField D M) (hd : d ≠ 0)
    (hg : canonicalDegree d ≤ 2*(g:ℤ)-2) : SevenBound D g := by
  intro S t p hs hc ht hi hn hpos
  have hp : Transcendental D p := by
    intro ha
    have hh : p ∈ algebraicClosure D M := mem_algebraicClosure_iff.mpr ha
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure D M)] at hh
    obtain ⟨a,rfl⟩ := mem_bot.mp hh
    have hz : mapDegree S id (algebraMap D M a) = 0 := by
      apply sum_eq_zero
      intro v hv
      rw [id_eq,poleOrder,(hs v hv).constant_order a]
      rfl
    omega
  have he := h.ramification_le hd hp hs
  rw [← h.degree hs hc hp] at he
  have hh : ((∑ v ∈ S, ∑ i, (fiberMult v p (t i)-1) : ℕ) : ℤ) ≤
      ∑ v ∈ S, ramificationTerm d p v := by
    rw [Nat.cast_sum]
    exact sum_le_sum fun v hv => h.seven_local (hs v hv) hd hp ht hi hn
  simp only [id_eq]
  omega

end Septic
