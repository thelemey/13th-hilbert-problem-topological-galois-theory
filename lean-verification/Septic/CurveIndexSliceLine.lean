import Septic.CurveIndexSliceDegree
import Septic.CurveIndexSliceConstruct
import Septic.NinetyExistence

/-! Записка 04. §4. Группа и степень упорядоченного накрытия на прямой u = 1. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}

theorem slice_line (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (hj : j = 1 ∨ j = 2) :
    ∃ (L : IntermediateField k (Ambient k)) (t : L) (u : Label → L),
      (t : Ambient k) = coordinate k ∧ SliceModel k j t u ∧
      Function.Injective u ∧ finrank k⟮t⟯ L = 5040 ∧
      ∃ ρ : Perm Label ≃* (L ≃ₐ[k⟮t⟯] L), ∀ g i, ρ g (u i) = u (g i) := by
  letI : CharZero (Ambient k) := charZero_of_injective_algebraMap (algebraMap k (Ambient k)).injective
  obtain ⟨L,t,u,he,m⟩ := construct_slice hj (Ninety.transcendental k)
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  exact ⟨L,t,u,he,m,m.inj,m.degree,m.galois⟩

end Septic.CurveIndex
