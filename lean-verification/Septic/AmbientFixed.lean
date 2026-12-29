import Septic.MoveCoordinate
import Septic.AmbientAutomorphism
import Septic.PencilDescent

/-! Записка 50. Неподвижные элементы над произвольным подполем в характеристике нуль. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

theorem fixed_over [IsAlgClosed M] [CharZero M] {x : M}
    (h : ∀ σ : M ≃ₐ[D] M, σ x = x) : x ∈ D := by
  have ha : IsAlgebraic D x := by
    by_contra hn
    obtain ⟨σ,hσ⟩ := many_conjugates (show Transcendental D x from hn) 2
    exact (by decide : (0 : Fin 2) ≠ 1) (hσ ((h _).trans (h _).symm))
  let C := algebraicClosure D M
  let p : C := ⟨x,mem_algebraicClosure_iff.mpr ha⟩
  letI : NoZeroSMulDivisors D C := by
    constructor
    intro a b hh
    rw [Algebra.smul_def] at hh
    exact (mul_eq_zero.mp hh).imp (fun h => (map_eq_zero_iff _ (algebraMap D C).injective).mp h) id
  letI : IsAlgClosed C := (IsAlgClosed.algebraicClosure_eq_bot_iff C M).mp
    (algebraicClosure.algebraicClosure_eq_bot D M)
  letI : IsAlgClosure D C := ⟨inferInstance,inferInstance⟩
  letI : IsGalois D C := ⟨⟩
  have he (σ : C ≃ₐ[D] C) : σ p = p := by
    obtain ⟨τ,hτ⟩ := extend_ambient (M := M) σ.toRingEquiv
    have hc (a : D) : τ (algebraMap D M a) = algebraMap D M a := by
      conv_lhs => rw [IsScalarTower.algebraMap_apply D C M,hτ]
      exact congrArg (algebraMap C M) (σ.commutes a)
    exact Subtype.ext ((hτ p).symm.trans (h (AlgEquiv.ofRingEquiv hc)))
  have hp : p ∈ fixedField (⊤ : Subgroup (C ≃ₐ[D] C)) :=
    (mem_fixedField_iff _ _).mpr (fun σ _ => he σ)
  rw [InfiniteGalois.fixedField_bot] at hp
  obtain ⟨y,hy⟩ := mem_bot.mp hp
  exact (show (y : M) = x from congrArg C.val hy) ▸ y.property

end Septic.Descent
