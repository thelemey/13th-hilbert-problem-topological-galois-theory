import Septic.PlacesInitial

/-! Записка 59. §5. Циклическая группа значений для параметра с нулевым вычетом. -/
namespace Septic.Places
open Finset Torus HasseWitt MvPolynomial IntermediateField
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {V : ValuationSubring Ω} {n : ℕ} {x : Fin n → Ω} {t : Ω}

theorem power_single (V : ValuationSubring Ω) (t : Ω) (a : Fin 1 →₀ ℕ) :
    powerValue V ![t] a = V.valuation t ^ a 0 := by
  simp [powerValue,map_pow]

theorem single_injective (hn : t ≠ 0) (ht : Reduces V t 0) :
    Function.Injective (powerValue V ![t]) := by
  intro a b he
  rw [power_single,power_single] at he
  have hp : 0 < V.valuation t := lt_of_le_of_ne zero_le' ((map_ne_zero _).mpr hn).symm
  have hh := (pow_right_strictAnti₀ hp (reduces_zero_iff.mp ht)).injective he
  apply Finsupp.ext
  intro i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact hh

theorem single_nonzero (hn : t ≠ 0) (i : Fin 1) : ![t] i ≠ 0 := by
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact hn

def CyclicOn (V : ValuationSubring Ω) (t : Ω) (s : Set Ω) : Prop :=
  ∀ z ∈ s, z ≠ 0 → ∃ n : ℤ, V.valuation z = V.valuation t ^ n

theorem rational_cyclic (hc : ConstantUnits M V) (hn : t ≠ 0) (ht : Reduces V t 0) :
    CyclicOn V t (generated M ![t]) := by
  intro z hz hne
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_range_iff M ![t] _).mp hz
  have hp : p ≠ 0 := by rintro rfl;simp at hne
  have hq : q ≠ 0 := by rintro rfl;simp at hne
  obtain ⟨a,_,_,ha,_⟩ := initial_term hc (single_nonzero hn) (single_injective hn ht) hp
  obtain ⟨b,_,_,hb,_⟩ := initial_term hc (single_nonzero hn) (single_injective hn ht) hq
  refine ⟨(a 0 : ℤ) - b 0,?_⟩
  rw [map_div₀,ha,hb,power_single,power_single,zpow_sub₀ ((map_ne_zero _).mpr hn),
    zpow_natCast,zpow_natCast]

end Septic.Places
