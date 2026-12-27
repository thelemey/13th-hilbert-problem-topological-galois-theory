import Septic.TwoExternal
import Septic.QuadraticZero

/-! Записка 43, лемма 2. Исключение полюсов оставляет квадратичную
скорость исходной конфигурации. Её двойное отношение убивает
направление на D, а три метки убивают скорости p,q. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

variable {k M : Type} [Field k] [Field M] [Algebra k M] {p q : M}
    {D : IntermediateField k M} {t : Label → M}

theorem moving_distinct (hq : Transcendental D⟮p⟯ q) : p - q ≠ 0 :=
  distinct_from_pole hq (mem_adjoin_simple_self D p)

theorem second_pole (hq : Transcendental D⟮p⟯ q) {x : M} (hx : x ∈ D) : x - q ≠ 0 :=
  distinct_from_pole hq (D⟮p⟯.algebraMap_mem (⟨x,hx⟩ : D))

variable [CharZero k] [CharZero M] [IsAlgClosed k]

omit [CharZero M] in
theorem velocity_kills_curve (hd : Algebra.trdeg k D = 1) (ht : ∀ i, t i ∈ D)
    (hi : Function.Injective t) (r : Realizes k t) (d : Derivation k M M)
    (hv : QuadraticVelocity d t) : ∀ a ∈ D, d a = 0 := by
  have hn : normalized t 3 ∈ D := by
    unfold normalized cross
    exact D.div_mem (D.mul_mem (D.sub_mem (ht _) (ht _)) (D.sub_mem (ht _) (ht _)))
      (D.mul_mem (D.sub_mem (ht _) (ht _)) (D.sub_mem (ht _) (ht _)))
  exact curve_killed D hd hn (normalized_outside r hi) d (normalized_of_velocity d hv 3)

theorem moving_rigid (hd : Algebra.trdeg k D = 1) (hm : Algebra.trdeg k M = 3)
    (ht : ∀ i, t i ∈ D) (hi : Function.Injective t) (r : Realizes k t)
    (hp : Transcendental D p) (hq : Transcendental D⟮p⟯ q) (d : Derivation k M M)
    (hv : QuadraticVelocity d (fun i => moving p q (t i)^2)) : d = 0 := by
  obtain ⟨A,B,C,h⟩ := hv
  obtain ⟨b,hb,hb'⟩ := curve_velocities D hd ht
  obtain ⟨l,hl⟩ := hb' d
  have h₁ (i : Label) := distinct_from_pole hp (ht i)
  have h₂ (i : Label) := second_pole hq (ht i)
  have he (i : Label) := expanded_equation d (h₁ i) (h₂ i) (h i)
  have hne := moving_distinct hq
  have hne' := sub_ne_zero.mpr (sub_ne_zero.mp hne).symm
  have hc := two_poles hi ht hb hp hq (l := 2*(p-q)*l) (fun i => by
    rw [mul_assoc,← hl]; exact he i)
  have ha := (mul_eq_zero.mp hc.1).resolve_right (pow_ne_zero _ hne)
  have hz := (mul_eq_zero.mp hc.2).resolve_right (pow_ne_zero _ hne')
  subst A C
  simp only [zero_mul,add_zero,zero_add] at he
  let m := 2*(p-q)
  have hn : m ≠ 0 := mul_ne_zero two_ne_zero hne
  have hvel : QuadraticVelocity d t := by
    refine ⟨(-2*q*d p + 2*p*d q + B*p*q)/m,(2*d p-2*d q-B*(p+q))/m,B/m,fun i => ?_⟩
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div,eq_div_iff hn,mul_comm]
    exact he i
  have hk := velocity_kills_curve hd ht hi r d hvel
  have h₀ (i : Label) := moving_equation d (h₁ i) (h₂ i) (h i)
  simp only [hk _ (ht _),zero_mul,mul_zero,add_zero] at h₀
  obtain ⟨hu,hw⟩ := moving_zero hi hne h₀
  exact external_zero hd hm hp hq d hk hu hw

end Septic
