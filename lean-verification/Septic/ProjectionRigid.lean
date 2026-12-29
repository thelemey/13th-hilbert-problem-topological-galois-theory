import Septic.ProjectionChart

/-! Записка 50. Восстановление двух параметров проекции по семи парам меток с точностью до смены цели. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
open Polynomial

theorem quartic_coefficients (ht : Function.Injective t) {a b c d e : M}
    (h : ∀ i, a + b*t i + c*(t i)^2 + d*(t i)^3 + e*(t i)^4 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  let P := C a+C b*X+C c*X^2+C d*X^3+C e*X^4
  have hd : P.natDegree ≤ 4 := by unfold P; compute_degree!
  have hh : P = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P ht
    (by intro i; simpa [P] using h i) (hd.trans_lt (by decide))
  have hz (n) : P.coeff n = 0 := by rw [hh,coeff_zero]
  have h₀ := hz 0
  have h₁ := hz 1
  have h₂ := hz 2
  have h₃ := hz 3
  have h₄ := hz 4
  simp [P,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h₀ h₁ h₂ h₃ h₄
  exact ⟨h₀,h₁,h₂,h₃,h₄⟩

variable {p q r s : M}

theorem image_rigid (ht : Function.Injective t) (hp : p^2 ≠ q)
    (hf : ∀ i, t i+p ≠ 0) (hg : ∀ i, t i+r ≠ 0)
    (h : ProjectivePair (imageAt t p q) (imageAt t r s)) : p = r ∧ q = s := by
  obtain ⟨a,b,c,d,hd,he⟩ := h
  have eq (i) :
      (c*q*s-d*p*s+a*q*r-b*p*r) + (-d*s+a*q-b*(p+r))*t i +
      (-c*(q+s)+d*p-a*r-b)*t i^2 + (d-a)*t i^3 + c*t i^4 = 0 := by
    have hh := he i
    unfold imageAt at hh
    have hn := hf i
    have hm := hg i
    field_simp at hh
    linear_combination hh
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := quartic_coefficients ht eq
  subst c
  rw [sub_eq_zero] at h₃
  subst d
  have ha : a ≠ 0 := fun he => hd (by simp [he])
  have he : p = r := by
    apply mul_left_cancel₀ (mul_ne_zero ha (sub_ne_zero.mpr hp))
    linear_combination h₀ - p*h₁ + p^2*h₂
  subst r
  have hb : b = 0 := by linear_combination -h₂
  subst b
  exact ⟨rfl,mul_left_cancel₀ ha (by linear_combination h₁)⟩

theorem Projection.unique (ht : Function.Injective t)
    (h : Projection t z p q) (g : Projection t z r s) : p = r ∧ q = s :=
  image_rigid ht h.regular h.finite g.finite (h.pair.symm.trans g.pair)

end Septic.Descent
