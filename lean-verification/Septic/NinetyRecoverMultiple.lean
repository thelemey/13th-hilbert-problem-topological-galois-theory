import Septic.NinetyRecoverBase
import Septic.NinetyRecoverDegree

/-! Записка 52. §8. Делимость над произвольным исходным подполем, над которым надполе алгебраично. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
open Descent Price.Scalar
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K Y F : IntermediateField k Ω}
variable {B D M N : Type} [Field B] [Field D] [Field M] [Field N]
    [Algebra B D] [Algebra D M] [Algebra D N] [Algebra k M] [Algebra M Ω]
    [Algebra B Ω] [Algebra D Ω] [IsScalarTower k M Ω] [IsScalarTower D M Ω]
    [IsScalarTower B D Ω]

def Multiple (K : IntermediateField k Ω) (w : Label → Ω) : Prop :=
  ∀ Y : IntermediateField k Ω, K ≤ Y → 0 < extensionDegree K Y →
    (∀ a, w a ∈ Y) → 90 ∣ extensionDegree K Y

theorem multiple_section [IsAlgClosed Ω] [CharZero Ω] [CharZero D]
    [Normal B D] [FiniteDimensional D N] [Algebra.IsAlgebraic K Ω]
    (hc : algebraicClosure D M = ⊥) (hK : ∀ a ∈ K, ∃ m : M, algebraMap M Ω m = a)
    {q : B} (hs : Separates K q) (j : N →ₐ[D] Ω) {w : Label → N}
    (hw : adjoin D (Set.range w) = ⊤) (hr : Recovers K (algebraMap B D q) w)
    (hd : finrank D N = 90) : Multiple K (j ∘ w) := by
  intro Y h hp hy
  rw [← hd]
  exact degree_from_recovery hc hK h hp (recovered_base hs hr j h hy) j hw hy

end Septic.Ninety
