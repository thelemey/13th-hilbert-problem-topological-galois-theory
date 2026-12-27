import Septic.FreeCross
import Septic.Reduction

/-! Записка 45, §8. Свобода двойных отношений переносится
в поле вычетов при вложении поля констант слоя. -/
namespace Septic
open IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t : Label → M}
    {V : ValuationSubring M} [Algebra k (Resid V)] {u : Label → Resid V}

theorem FreeCross.residue (h : FreeCross k t) {D : IntermediateField k M}
    (ht : ∀ i, t i ∈ D) (φ : D →ₐ[k] Resid V)
    (hφ : ∀ a : D, Reduces V (a : M) (φ a)) (hu : ∀ i, Reduces V (t i) (u i)) :
    FreeCross k u := by
  let z (i : Label) : D := ⟨t i,ht i⟩
  have he (i) : u i = φ (z i) := (hu i).unique (hφ (z i))
  intro i a b c h₁ h₂ h₃ h₄ h₅ h₆
  have hh : Transcendental k (cross z i a b c) := by
    intro ha
    apply h i a b c h₁ h₂ h₃ h₄ h₅ h₆
    exact ha.algHom D.val
  have hz : cross u i a b c = φ (cross z i a b c) := by
    simp only [cross,he,map_div₀,map_mul,map_sub]
  rw [hz]
  exact fun ha => hh ((isAlgebraic_algHom_iff φ φ.injective).mp ha)

theorem ProjectivePair.free_of_action [IsAlgClosed k]
    (r : Realizes k t) (hi : Function.Injective t) {w : Label → M}
    (h : ProjectivePair t w) : FreeCross k w :=
  (free_cross r hi).projective h

end Septic
