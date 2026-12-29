import Septic.AmbientFixed
import Septic.CubicStep

/-! Записка 50. Два возможных значения всех сопряжений дают явное квадратное уравнение. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
open Module Polynomial

variable {x y : M}

def QuadraticOver (D : IntermediateField k M) (x : M) : Prop :=
  ∃ a b : D, x^2+(a : M)*x+(b : M) = 0

theorem square_over (hx : x^2 ∈ D) : QuadraticOver D x := by
  refine ⟨0,⟨-x^2,D.neg_mem hx⟩,?_⟩
  change x^2+(0:M)*x+ -x^2 = 0
  ring

theorem two_conjugates [CharZero M] [IsAlgClosed M]
    (h : ∀ σ : M ≃ₐ[D] M, σ x = x ∨ σ x = y) : QuadraticOver D x := by
  by_cases hf : ∀ σ : M ≃ₐ[D] M, σ x = x
  · exact square_over (pow_mem (fixed_over hf) 2)
  push Not at hf
  obtain ⟨τ,hτ⟩ := hf
  have he := (h τ).resolve_left hτ
  have hn : x ≠ y := fun he' => hτ (he.trans he'.symm)
  have swaps (σ : M ≃ₐ[D] M) : σ x = x ∧ σ y = y ∨ σ x = y ∧ σ y = x := by
    have hh : σ y = x ∨ σ y = y := by
      simpa only [AlgEquiv.trans_apply,he] using h (τ.trans σ)
    rcases h σ with h₁|h₁
    · exact .inl ⟨h₁,hh.resolve_left (fun h₂ => σ.injective.ne hn (h₁.trans h₂.symm))⟩
    exact .inr ⟨h₁,hh.resolve_right (fun h₂ => σ.injective.ne hn (h₁.trans h₂.symm))⟩
  have ha : -(x+y) ∈ D := by
    apply fixed_over
    intro σ
    rcases swaps σ with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [h₁,h₂,add_comm]
  have hb : x*y ∈ D := by
    apply fixed_over
    intro σ
    rcases swaps σ with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [h₁,h₂,mul_comm]
  refine ⟨⟨_,ha⟩,⟨_,hb⟩,?_⟩
  change x^2+ -(x+y)*x+x*y = 0
  ring

theorem quadratic_bound_aux {D : Type} [Field D] [Algebra D M] (a b : D)
    (he : x^2+algebraMap D M a*x+algebraMap D M b = 0) :
    FiniteDimensional D D⟮x⟯ ∧ finrank D D⟮x⟯ ∣ 2 := by
  let P := X^2+C a*X+C b
  have hd : P.natDegree = 2 := by unfold P; compute_degree!
  have hn : P ≠ 0 := by intro hh; simp [hh] at hd
  have hz : aeval x P = 0 := by
    simp only [P,map_add,map_mul,map_pow,aeval_X,aeval_C]
    exact he
  have hi : IsIntegral D x := (show IsAlgebraic D x from ⟨P,hn,hz⟩).isIntegral
  letI : FiniteDimensional D D⟮x⟯ := IntermediateField.adjoin.finiteDimensional hi
  have hl : finrank D D⟮x⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd D x hz) hn).trans_eq hd
  have hp := finrank_pos (R := D) (M := D⟮x⟯)
  refine ⟨inferInstance,?_⟩
  interval_cases finrank D D⟮x⟯ <;> decide

theorem QuadraticOver.bound (h : QuadraticOver D x) :
    FiniteDimensional D D⟮x⟯ ∧ finrank D D⟮x⟯ ∣ 2 := by
  obtain ⟨a,b,he⟩ := h
  exact quadratic_bound_aux a b he

end Septic.Descent
