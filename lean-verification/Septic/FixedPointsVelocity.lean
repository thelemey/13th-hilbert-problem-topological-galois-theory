import Septic.MovingRanks

/-! Записка 44, §9. При неподвижной семёрке и двух независимых
критических точках квадратичная скорость образа заставляет обе
критические точки оставаться неподвижными. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {F B Ω : Type} [Field F] [Field B] [Field Ω] [Algebra F Ω] [Algebra B Ω]
    {A : IntermediateField F Ω} {x : Label → Ω} {p q : Ω}

def criticalImage (p q : Ω) (x : Label → Ω) (i : Label) := moving p q (x i)^2

theorem fixed_points_velocity [CharZero Ω] (hx : Function.Injective x) (hm : ∀ i, x i ∈ A)
    (hp : Transcendental A p) (hq : Transcendental A⟮p⟯ q)
    (d : Derivation B Ω Ω) (hd : ∀ i, d (x i) = 0)
    (hv : QuadraticVelocity d (criticalImage p q x)) : d p = 0 ∧ d q = 0 := by
  obtain ⟨U,V,W,h⟩ := hv
  have h₁ (i : Label) := distinct_from_pole hp (hm i)
  have h₂ (i : Label) := second_pole hq (hm i)
  have he (i : Label) := expanded_equation d (h₁ i) (h₂ i) (h i)
  have hne := moving_distinct hq
  have hne' := sub_ne_zero.mpr (sub_ne_zero.mp hne).symm
  have hc := two_poles hx hm hm hp hq (l := 0) (fun i => by
    simpa only [hd,mul_zero,zero_mul] using he i)
  have ha := (mul_eq_zero.mp hc.1).resolve_right (pow_ne_zero _ hne)
  have hz := (mul_eq_zero.mp hc.2).resolve_right (pow_ne_zero _ hne')
  subst U W
  have h₀ (i : Label) := moving_equation d (h₁ i) (h₂ i) (h i)
  simp only [hd,zero_mul,mul_zero,add_zero] at h₀
  exact moving_zero hx hne h₀

theorem algebraic_of_all_derivations [CharZero Ω] {v : Ω}
    (h : ∀ d : Derivation B Ω Ω, d v = 0) : IsAlgebraic B v := by
  by_contra hn
  obtain ⟨d,hd⟩ := coordinates_of_independent
    (algebraicIndependent_iff_transcendental.mpr (show Transcendental B v from hn))
  have he : d 0 v = 1 := (hd 0 0).trans (if_pos rfl)
  exact one_ne_zero (he.symm.trans (h _))

end Septic
