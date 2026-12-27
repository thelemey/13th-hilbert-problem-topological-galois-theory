import Septic.Theta
import Septic.CurveShift

/-! Записка 41, §10. Ядро дифференциала нормировки в координатах
поля разложения. Доказательство использует производную дроби. -/
namespace Septic
open IntermediateField

variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}

def QuadraticVelocity (d : Derivation k M M) (y : Label → M) : Prop :=
  ∃ u v w : M, ∀ i, d (y i) = u + v*y i + w*y i^2

theorem velocity_of_normalized (d : Derivation k M M) (hi : Function.Injective y)
    (hz : ∀ i, d (normalized y i) = 0) : QuadraticVelocity d y := by
  let a := y 0
  let c := y 2
  let r := (y 1 - c) / (y 1 - a)
  have hr : r ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (hi.ne (by decide))) (sub_ne_zero.mpr (hi.ne (by decide)))
  have ht : r * (a-c) ≠ 0 := mul_ne_zero hr (sub_ne_zero.mpr (hi.ne (by decide)))
  refine ⟨(r*(a*d c-c*d a)-d r*a*c)/(r*(a-c)),
    (r*(d a-d c)+d r*(a+c))/(r*(a-c)),-d r/(r*(a-c)),?_⟩
  intro i
  have he : (y i-c)*d (r*(y i-a)) - r*(y i-a)*d (y i-c) = 0 := by
    by_cases h : y i = c
    · rw [h,sub_self,map_zero,zero_mul,mul_zero,sub_zero]
    have hn : normalized y i = r*(y i-a)/(y i-c) := by
      unfold normalized cross r a c
      rw [div_mul_eq_mul_div,div_div]
      congr 1 <;> ring
    have hh := hz i
    rw [hn,d.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr h)))
  simp only [d.leibniz,map_sub,smul_eq_mul] at he
  have comb (A B C T X : M) : A/T + B/T*X + C/T*X^2 = (A+B*X+C*X^2)/T := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div]
  rw [comb,eq_div_iff ht]
  linear_combination he

theorem normalized_of_velocity (d : Derivation k M M) (hv : QuadraticVelocity d y) (i : Label) :
    d (normalized y i) = 0 := by
  obtain ⟨u,v,w,h⟩ := hv
  rw [normalized,cross,d.leibniz_div]
  suffices hh : ((y i-y 2)*(y 1-y 0)) • d ((y i-y 0)*(y 1-y 2)) -
      ((y i-y 0)*(y 1-y 2)) • d ((y i-y 2)*(y 1-y 0)) = 0 by rw [hh,smul_zero]
  simp only [d.leibniz,map_sub,smul_eq_mul,h]
  ring

theorem theta_velocity [CharZero k] [CharZero M] (ht : Algebra.trdeg k M = 3)
    (r : Realizes k y) (hi : Function.Injective y) :
    theta k y = 0 ↔ ∃ d : Derivation k M M, d ≠ 0 ∧ QuadraticVelocity d y := by
  rw [theta_zero_iff r hi]
  constructor
  · intro hl
    obtain ⟨d,hn,hz⟩ := exists_direction _ (hl.trans_eq ht.symm)
    exact ⟨d,hn,velocity_of_normalized d hi
      (fun i => hz _ (subset_adjoin k _ (Set.mem_range_self i)))⟩
  · rintro ⟨d,hn,hv⟩
    have he : crossField k y ≤ constants d := by
      apply adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      exact normalized_of_velocity d hv i
    exact lt_of_le_of_lt (trdeg_le_of_injective (inclusion he) (inclusion he).injective)
      (trdeg_constants d hn ht)

end Septic
