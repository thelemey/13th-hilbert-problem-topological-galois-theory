import Septic.CurveIndexSurfacePrimeStep
import Septic.CurveIndexPencilIntegral

/-! Записка 04. §7. Простота идеалов на всех пяти ступенях флага в семи координатах. -/
namespace Septic.CurveIndex
open Finset MvPolynomial Cost
open scoped Classical
variable {k : Type} [Field k] {m n r : ℕ} {I : Ideal (RootRing k n)}

theorem prefix_five (k : Type) [Field k] :
    prefixIdeal k 7 5 = sparseIdeal k 1 := by
  apply le_antisymm
  · apply prefix_le.mpr
    intro d hd hm
    exact sparse_esymm.mp le_rfl d (by unfold chosen;omega)
  apply sparse_esymm.mpr
  intro d hd
  unfold chosen at hd
  exact prefix_le.mp le_rfl d hd.1 (by omega)

theorem septic_prefix_prime (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (hd : m ≤ 5) : (prefixIdeal k 7 m).IsPrime := by
  apply prefix_prime_below (by decide : 5 < 7) _ hd
  rw [prefix_five]
  exact sparse_prime k (.inl rfl)

theorem surface_prime (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    (coneIdeal k 4 3).IsPrime := septic_prefix_prime k (m:=4) (by decide)

end Septic.CurveIndex
