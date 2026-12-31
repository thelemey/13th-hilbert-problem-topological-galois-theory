import Septic.CurveIndexSurfaceForms
import Mathlib.RingTheory.Nullstellensatz

/-! Записка 04. §7, лемма 4. Устойчивость цели и поле общей точки с заданным действием. -/
namespace Septic.CurveIndex
open Finset Matrix MvPolynomial IntermediateField
open scoped Classical Matrix IntermediateField
variable {C₀ E I G : Type} [Field C₀] [Field E] [Algebra C₀ E] [Group G]
    [Fintype I] [DecidableEq I] {σ : G →* (E ≃ₐ[C₀] E)} {R : G →* Matrix I I C₀}
    {P : Ideal (MvPolynomial I C₀)} {d δ : ℕ}

def LinearStable (R : G →* Matrix I I C₀) (P : Ideal (MvPolynomial I C₀)) : Prop :=
  ∀ (M : Type) [Field M] [Algebra C₀ M] [IsAlgClosed M] (g : G) (z : I → M),
    z ∈ zeroLocus M P → changeMatrix M (R g) *ᵥ z ∈ zeroLocus M P

def LinearSection (σ : G →* (E ≃ₐ[C₀] E)) (R : G →* Matrix I I C₀)
    (P : Ideal (MvPolynomial I C₀)) (δ : ℕ) : Prop :=
  ∃ (N : Type) (_ : Field N) (_ : Algebra C₀ N) (_ : Algebra E N) (_ : IsScalarTower C₀ E N)
    (ρ : G →* (N ≃ₐ[C₀] N)) (w : I → N),
    Module.finrank E N = δ ∧ (∀ g a, ρ g (algebraMap E N a) = algebraMap E N (σ g a)) ∧
    (∀ g, ρ g ∘ w = changeMatrix N (R g⁻¹) *ᵥ w) ∧ adjoin E (Set.range w) = ⊤ ∧
    RingHom.ker (aeval w : MvPolynomial I C₀ →ₐ[C₀] N) = P

end Septic.CurveIndex
