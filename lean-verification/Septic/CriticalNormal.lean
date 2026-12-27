import Septic.QuadraticNormal

/-! Записки 41 и 45. Если бесконечность критическая, старшие
два коэффициента числителя и знаменателя пропорциональны.
Дробно-линейная замена в цели даёт многочлен. -/
namespace Septic
open IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]
    {E : IntermediateField k Ω} {x z a b c d e f : Ω}

theorem critical_normal (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E)
    (hd : d ∈ E) (he : e ∈ E) (hf : f ∈ E) (hz : z ∉ E)
    (hq : d*x^2+e*x+f ≠ 0) (hr : z = (a*x^2+b*x+c)/(d*x^2+e*x+f))
    (hw : a*e = b*d) : OneSquare E x z := by
  by_cases hh : d = 0 ∧ e = 0
  · obtain ⟨rfl,rfl⟩ := hh
    apply polynomial_normal (E.div_mem ha hf) (E.div_mem hb hf) (E.div_mem hc hf) hz
    rw [hr,zero_mul,zero_mul,zero_add,zero_add,add_div,add_div,div_mul_eq_mul_div,
      div_mul_eq_mul_div]
  have hl : ∃ t ∈ E, a = t*d ∧ b = t*e := by
    by_cases hn : d = 0
    · have hne : e ≠ 0 := fun h => hh ⟨hn,h⟩
      exact ⟨b/e,E.div_mem hb he,by rw [hn,mul_zero] at hw ⊢
                                    exact (mul_eq_zero.mp hw).resolve_right hne,
        (div_mul_cancel₀ _ hne).symm⟩
    refine ⟨a/d,E.div_mem ha hd,(div_mul_cancel₀ _ hn).symm,?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff hn,hw]
  obtain ⟨t,ht,ht₁,ht₂⟩ := hl
  have hn : z-t ≠ 0 := sub_ne_zero.mpr fun h => hz (h.symm ▸ ht)
  let u := c-t*f
  have hu : u ∈ E := E.sub_mem hc (E.mul_mem ht hf)
  have he' : (z-t)*(d*x^2+e*x+f) = u := by
    unfold u
    rw [ht₁,ht₂] at hr
    linear_combination (eq_div_iff hq).mp hr
  have hv : (z-t)⁻¹ ∉ E := by
    intro h
    have hh := E.add_mem (E.inv_mem h) ht
    rw [inv_inv,sub_add_cancel] at hh
    exact hz hh
  have hn' : u ≠ 0 := he' ▸ mul_ne_zero hn hq
  have h₀ : (z-t)⁻¹ = d/u*x^2 + e/u*x + f/u := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← add_div,eq_div_iff hn',
      ← he',inv_mul_cancel_left₀ hn]
  have h₁ := polynomial_normal (E.div_mem hd hu) (E.div_mem he hu) (E.div_mem hf hu) hv h₀
  have h₂ := (Mobius.reciprocal E (inv_ne_zero hn)).trans (Mobius.shift ht _)
  rw [inv_inv,sub_add_cancel] at h₂
  exact h₁.right h₂

end Septic
