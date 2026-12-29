import Septic.HasseTracePair
import Septic.HasseTripleDerivative
import Mathlib.Tactic.LinearCombination

/-! Записка 55. §6. Две независимые строки в вычетах дают одновременно конечность расширения и единственность вложения с данными вычетами. -/
namespace Septic.HasseWitt
open IntermediateField
open scoped IntermediateField
variable {A Ω : Type} [Field A] [Field Ω] [Algebra A Ω]
    {V : ValuationSubring Ω} {b c u v : Ω} {r s p q m n : Resid V}

def LinearReduction (V : ValuationSubring Ω) (p q : Resid V) (u v : Ω) : Prop :=
  ∃ d e : Ω, Reduces V d p ∧ Reduces V e q ∧ d*u + e*v = 0

theorem LinearReduction.solve (h₁ : LinearReduction V p q u v)
    (h₂ : LinearReduction V m n u v) (hd : p*n - q*m ≠ 0) : u = 0 ∧ v = 0 := by
  obtain ⟨d,e,hd',he,h⟩ := h₁
  obtain ⟨f,g,hf,hg,h'⟩ := h₂
  have hn := ((hd'.mul hg).sub (he.mul hf)).ne_zero hd
  constructor
  · apply (mul_eq_zero.mp (show (d*g-e*f)*u = 0 by linear_combination g*h - e*h')).resolve_left hn
  apply (mul_eq_zero.mp (show (d*g-e*f)*v = 0 by linear_combination d*h' - f*h)).resolve_left hn

structure JacobianRow (A : Type) [Field A] [Algebra A Ω] (V : ValuationSubring Ω)
    (b c : Ω) (r s p q : Resid V) : Prop where
  tangent : ∀ D : Derivation A Ω Ω, LinearReduction V p q (D b) (D c)
  secant : ∀ (σ : A⟮b,c⟯ →ₐ[A] Ω) (X Y : A⟮b,c⟯), X.val = b → Y.val = c →
    Reduces V (σ X) r → Reduces V (σ Y) s → LinearReduction V p q (σ X-b) (σ Y-c)

variable (h₁ : JacobianRow A V b c r s p q) (h₂ : JacobianRow A V b c r s m n)
    (hd : p*n - q*m ≠ 0)
include h₁ h₂ hd

theorem JacobianRow.isolated : IsolatedPair A V b c r s := by
  intro σ hX hY
  let X : A⟮b,c⟯ := ⟨b,mem_adjoin_pair_left A b c⟩
  let Y : A⟮b,c⟯ := ⟨c,mem_adjoin_pair_right A b c⟩
  obtain ⟨hu,hv⟩ := (h₁.secant σ X Y rfl rfl hX hY).solve
    (h₂.secant σ X Y rfl rfl hX hY) hd
  exact ⟨sub_eq_zero.mp hu,sub_eq_zero.mp hv⟩

theorem JacobianRow.finite [CharZero Ω] : FiniteDimensional A A⟮b,c⟯ := by
  have h (D : Derivation A Ω Ω) := (h₁.tangent D).solve (h₂.tangent D) hd
  exact finiteDimensional_adjoin_pair
    (algebraic_of_derivations (A:=A) fun D => (h D).1).isIntegral
    (algebraic_of_derivations (A:=A) fun D => (h D).2).isIntegral

end Septic.HasseWitt
