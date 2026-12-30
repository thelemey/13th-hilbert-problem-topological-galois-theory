import Septic.CurveIndexStarGroup
import Septic.CurveIndexStarPolygons
import Septic.CurveIndexOrbitGcd

/-! Записка 04. §7. Точный НОД индексов проективных стабилизаторов на C*. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical
variable {k : Type} [Field k] {x : Label → k} {g : A7} {t : k}

def starDegrees (k : Type) [Field k] : Set ℕ :=
  {n | ∃ x : Label → k, Star x ∧ (projectiveStabilizer x).index = n}

variable (k) [CharZero k] [IsAlgClosed k]

theorem heptagon_degree : 360 ∈ starDegrees k := by
  obtain ⟨x,hx,hs⟩ := heptagon k
  exact ⟨x,hx,by rw [hx.index,if_pos hs]⟩

theorem hexagon_degree : 840 ∈ starDegrees k := by
  obtain ⟨x,hx,hz⟩ := hexagon k
  have hn : ∑ i, x i ^ 6 ≠ 0 := by
    intro he
    obtain ⟨i,hi⟩ := hz
    exact (hx.sixth he).2 i hi
  exact ⟨x,hx,by rw [hx.index,if_neg hn,if_pos hz]⟩

theorem star_gcd : Nat.setGcd (starDegrees k) = 120 := by
  apply Nat.dvd_antisymm
  · have hh := Nat.dvd_gcd (Nat.setGcd_dvd_of_mem (heptagon_degree k))
      (Nat.setGcd_dvd_of_mem (hexagon_degree k))
    exact hh
  apply Nat.dvd_setGcd_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  rw [hx.index]
  split_ifs <;> decide

end Septic.CurveIndex
