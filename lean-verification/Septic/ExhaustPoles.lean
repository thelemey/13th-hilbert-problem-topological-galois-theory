import Septic.FormDimension

/-! Записка 49, §7. Полюс полной степени исчерпывает полярный дивизор. -/
namespace Septic
open Finset IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {d : Derivation F M M} {x a : M} {n : ℕ}

open Module

theorem CurveField.exhaust_poles [IsAlgClosed F] [CharZero M] (h : CurveField F M)
    (hx : Transcendental F x) (hv : CurvePlace F v) (hn : 0 < n)
    (hl : finrank F⟮x⟯ M ≤ n) (ho : placeOrder v x ≤ -(n:ℤ)) :
    SinglePole F v n x := by
  obtain ⟨S,hS,he⟩ := pole_divisor hx (finite_parameter h.fg h.trdeg hx)
  have hs : v ∈ S := (hS v).mpr ⟨hv,by omega⟩
  have ht : S.erase v = ∅ := by
    by_contra ht
    have hh := sum_neg (fun w hw => ((hS w).mp (mem_of_mem_erase hw)).2)
      (nonempty_iff_ne_empty.mpr ht)
    rw [← add_sum_erase _ _ hs] at he
    omega
  rw [← add_sum_erase _ _ hs,ht,sum_empty] at he
  refine ⟨fun hz => hx (hz.symm ▸ isAlgebraic_zero),by omega,?_⟩
  intro w hw hne
  by_contra! hh
  have h₀ : w ∈ S.erase v := mem_erase.mpr ⟨hne,(hS w).mpr ⟨hw,order_of_pole _ hh⟩⟩
  rw [ht] at h₀
  exact notMem_empty _ h₀

theorem CurveField.pole_exists [IsAlgClosed F] [CharZero M] (h : CurveField F M)
    (hx : Transcendental F x) : ∃ v, CurvePlace F v ∧ placeOrder v x < 0 := by
  letI := finite_parameter h.fg h.trdeg hx
  obtain ⟨S,hS,he⟩ := pole_divisor hx this
  have hs : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at he
    have := finrank_pos (R := F⟮x⟯) (M := M)
    omega
  obtain ⟨v,hv⟩ := hs
  exact ⟨v,(hS v).mp hv⟩

end Septic
