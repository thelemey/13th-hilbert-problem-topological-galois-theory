import Septic.SeriesParameter
import Septic.CurveEisenstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Реализация всех корней многочлена Эйзенштейна в поле
дробей формальных рядов. -/
namespace Septic.Curve
open Polynomial IntermediateField
open scoped IntermediateField PowerSeries

variable {m : ℕ} {F : Type} [Field F]

theorem reciprocal {x s : F} (hs : s ≠ 0) (h : x^(m+2) - x^2 + s^2 = 0) :
    x⁻¹^(m+2) - (s^2)⁻¹ * (x⁻¹^m - 1) = 0 := by
  have hn : x ≠ 0 := by
    intro he
    simp [he] at h
    contradiction
  rw [inv_pow,inv_pow,pow_add]
  rw [pow_add] at h
  field_simp
  linear_combination h

theorem cover_roots (k F : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] [Algebra k⟦X⟧ F] [IsScalarTower k k⟦X⟧ F]
    [IsFractionRing k⟦X⟧ F] (hm : 0 < m) :
    let t := parameter k F
    ∃ (y : Slots m → F) (σ : F ≃ₐ[k⟮t⟯] F), Function.Injective y ∧
      (∀ i, aeval (y i) (cover m (AdjoinSimple.gen k t)) = 0) ∧
      ∀ i, σ (y i) = y (interchange m i) := by
  intro t
  obtain ⟨r,hi,hr,ht⟩ := local_transposition k hm
  obtain ⟨σ,hσ⟩ := fraction_flip k F
  let j := algebraMap k⟦X⟧ F
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hs : j PowerSeries.X ≠ 0 :=
    fun h => PowerSeries.X_ne_zero (hj (h.trans (map_zero j).symm))
  refine ⟨fun i => (j (r i))⁻¹,σ,fun _ _ h => hi (hj (inv_injective h)),?_,?_⟩
  · intro i
    have hh := congrArg j (hr i)
    simp only [map_add,map_sub,map_pow,map_zero] at hh
    simp only [cover,map_sub,map_pow,map_mul,aeval_X,aeval_C,map_one]
    exact reciprocal hs hh
  · intro i
    rw [map_inv₀,hσ,ht]

end Septic.Curve
