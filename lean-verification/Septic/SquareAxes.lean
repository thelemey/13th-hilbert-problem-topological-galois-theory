import Septic.ProjectionRigid

/-! Записка 50. Семь пар значений определяют обе пары ветвления квадрата. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter

def squared (t : Label → M) := fun i => (t i)^2

theorem square_coeffs (hi : Function.Injective t)
    (h : GraphEq t u a b c e) (g : GraphEq (squared t) (squared u) p q r v) :
    v*b^2-q*e^2 = 0 ∧ 2*(v*a*b-q*c*e) = 0 ∧
    2*(r*a*b-p*c*e) = 0 ∧ r*a^2-p*c^2 = 0 := by
  have he (i) : v*b^2-q*e^2 + 2*(v*a*b-q*c*e)*t i +
      (v*a^2+r*b^2-p*e^2-q*c^2)*t i^2 + 2*(r*a*b-p*c*e)*t i^3 +
      (r*a^2-p*c^2)*t i^4 = 0 := by
    have hu := g i
    unfold squared at hu
    linear_combination (c*t i+e)^2 * hu -
      (r*t i^2+v)*((c*t i+e)*u i+(a*t i+b))*h i
  obtain ⟨h₁,h₂,_,h₃,h₄⟩ := quartic_coefficients hi he
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem square_axes [CharZero M] (hi : Function.Injective t)
    (hd : a*e-b*c ≠ 0) (h : GraphEq t u a b c e)
    (hf : p*v-q*r ≠ 0) (g : GraphEq (squared t) (squared u) p q r v) :
    (b = 0 ∧ c = 0 ∧ q = 0 ∧ r = 0) ∨ (a = 0 ∧ e = 0 ∧ p = 0 ∧ v = 0) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := square_coeffs hi h g
  have hn := mul_ne_zero (two_ne_zero : (2:M) ≠ 0) hf
  have hab : a*b = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hn
    linear_combination p*h₂ - q*h₃
  have hce : c*e = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hn
    linear_combination r*h₂ - v*h₃
  rcases mul_eq_zero.mp hab with ha|hb
  · have hb : b ≠ 0 := fun he => hd (by simp [ha,he])
    have hc : c ≠ 0 := fun he => hd (by simp [ha,he])
    have he := (mul_eq_zero.mp hce).resolve_left hc
    exact .inr ⟨ha,he,by simpa [ha,hc] using h₄,by simpa [he,hb] using h₁⟩
  have ha : a ≠ 0 := fun he => hd (by simp [hb,he])
  have he : e ≠ 0 := fun he => hd (by simp [hb,he])
  have hc := (mul_eq_zero.mp hce).resolve_right he
  exact .inl ⟨hb,hc,by simpa [hb,he] using h₁,by simpa [hc,ha] using h₄⟩

theorem square_change [CharZero M] (hi : Function.Injective t)
    (h : ProjectivePair t u) (g : ProjectivePair (squared t) (squared u)) :
    ∃ l : M, l ≠ 0 ∧ ((∀ i, u i = l * t i) ∨ (∀ i, u i * t i = l)) := by
  obtain ⟨a,b,c,e,hd,h⟩ := h
  obtain ⟨p,q,r,v,hf,g⟩ := g
  rcases square_axes hi hd h hf g with ⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_,_⟩
  · have ha : a ≠ 0 := fun hh => hd (by simp [hh])
    have he : e ≠ 0 := fun hh => hd (by simp [hh])
    refine ⟨a/e,div_ne_zero ha he,.inl fun i => ?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff he,mul_comm (u i)]
    simpa using h i
  have hb : b ≠ 0 := fun hh => hd (by simp [hh])
  have hc : c ≠ 0 := fun hh => hd (by simp [hh])
  refine ⟨b/c,div_ne_zero hb hc,.inr fun i => ?_⟩
  rw [eq_div_iff hc]
  linear_combination h i

end Septic.Descent
