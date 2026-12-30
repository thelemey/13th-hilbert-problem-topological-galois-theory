import Septic.PlacesCyclic
import Septic.PlacesExtend

/-! Записка 59. §5. Ограничение нормирования с униформизатором из основного поля. -/
namespace Septic.Places
open HasseWitt Torus
open scoped Classical
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {V : ValuationSubring Ω} {t : K}

theorem restrict_le {x y : K} (hy : y ≠ 0)
    (h : V.valuation (algebraMap K Ω x) ≤ V.valuation (algebraMap K Ω y)) :
    (restrictPlace K V).valuation x ≤ (restrictPlace K V).valuation y := by
  let W := restrictPlace K V
  have hm : x / y ∈ W := by
    change algebraMap K Ω (x / y) ∈ V
    rw [← V.valuation_le_one_iff,map_div₀,map_div₀,div_le_one₀]
    · exact h
    exact lt_of_le_of_ne zero_le' ((map_ne_zero _).mpr ((map_ne_zero _).mpr hy)).symm
  exact (W.valuation_le_iff x y).mpr ⟨⟨_,hm⟩,div_mul_cancel₀ _ hy⟩

theorem restrict_cyclic (ht : t ≠ 0)
    (h : CyclicOn V (algebraMap K Ω t) Set.univ) :
    CyclicOn (restrictPlace K V) t Set.univ := by
  intro z _ hz
  obtain ⟨n,hn⟩ := h (algebraMap K Ω z) trivial ((map_ne_zero _).mpr hz)
  have he : V.valuation (algebraMap K Ω z) = V.valuation (algebraMap K Ω (t^n)) := by
    rw [map_zpow₀,map_zpow₀,hn]
  refine ⟨n,?_⟩
  rw [← map_zpow₀]
  exact le_antisymm (restrict_le (zpow_ne_zero n ht) he.le) (restrict_le hz he.ge)

theorem restrict_zero (h : Reduces V (algebraMap K Ω t) 0) :
    Reduces (restrictPlace K V) t 0 := by
  obtain ⟨j,hj⟩ := restrict_residue K V
  let x : restrictPlace K V := ⟨t,hj.reflect h⟩
  refine ⟨x,rfl,j.injective ?_⟩
  rw [map_zero]
  exact (hj x).unique h

end Septic.Places
