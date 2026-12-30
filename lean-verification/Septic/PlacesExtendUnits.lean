import Septic.PlacesValueRelation
import Septic.TorusMonomialPlace

/-! Записка 59. §5. Тривиальность нормирования на всём алгебраическом расширении поля констант. -/
namespace Septic.Places
open HasseWitt Torus IsLocalRing
open scoped Classical
variable {C k Ω : Type} [Field C] [Field k] [Field Ω] [Algebra C k] [Algebra k Ω]
    [Algebra.IsAlgebraic C k] {V : ValuationSubring Ω}

theorem extend_units (r : C →+* Resid V)
    (hr : ∀ c, Reduces V (algebraMap k Ω (algebraMap C k c)) (r c)) : ConstantUnits k V := by
  letI : Algebra C Ω := ((algebraMap k Ω).comp (algebraMap C k)).toAlgebra
  letI : IsScalarTower C k Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc : ConstantUnits C V := constants_unit (j:=r) hr
  intro b hb
  have hn := (map_ne_zero (algebraMap k Ω)).mpr hb
  have ha : IsAlgebraic C (algebraMap k Ω b) :=
    (Algebra.IsAlgebraic.isAlgebraic (R:=C) b).algHom (IsScalarTower.toAlgHom C k Ω)
  obtain ⟨n,c,hp,he⟩ := value_power V hn ha
  have hne : c ≠ 0 := by
    intro hz
    rw [hz,map_zero,map_zero] at he
    exact pow_ne_zero n ((map_ne_zero _).mpr hn) he
  rw [hc _ hne] at he
  exact (pow_eq_one_iff_of_nonneg zero_le' hp.ne').mp he

theorem extend_reduction (r : C →+* Resid V)
    (hr : ∀ c, Reduces V (algebraMap k Ω (algebraMap C k c)) (r c)) :
    ∃ j : k →+* Resid V, (∀ a, Reduces V (algebraMap k Ω a) (j a)) ∧
      ∀ c, j (algebraMap C k c) = r c := by
  have h := extend_units r hr
  have hm (b : k) : algebraMap k Ω b ∈ V := by
    by_cases hz : b = 0
    · rw [hz,map_zero];exact V.zero_mem
    exact V.mem_of_valuation_le_one _ (h b hz).le
  let i := (algebraMap k Ω).codRestrict V.toSubring hm
  let j := (IsLocalRing.residue V).comp i
  have hj (b : k) : Reduces V (algebraMap k Ω b) (j b) := ⟨i b,rfl,rfl⟩
  exact ⟨j,hj,fun c => (hj _).unique (hr c)⟩

end Septic.Places
