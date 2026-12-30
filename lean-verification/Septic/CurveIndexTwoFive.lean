import Septic.CurveIndexBranchOrbit
import Septic.ThresholdGap

/-! Записка 04. §5. Нижняя оценка рода по двум различным орбитам с инерцией 2 и 5. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {F : IntermediateField k D} {w u : Point k D}
    {m e i j : ℕ} {S T : Finset (Point k D)}
open Threshold
variable [FiniteDimensional F D] (π : A7 ≃* Deck F)
include π

theorem sheet_prime {b : ℤ} (he : Nat.Prime e)
    (hw : Nat.card (inertia F w) = e)
    (hb : ∀ {g : A7}, orderOf g = e → b ≤ score g) :
    ((sheet F w).card : ℤ) * (((e-1:ℕ):ℤ) * b) ≤
      ∑ y ∈ sheet F w, Threshold.weight (localGroup π y) := by
  apply weight_bound
  intro y hy
  exact weight_prime he ((Nat.card_congr (localEquiv π y).toEquiv).trans
    ((sheet_order hy).trans hw)) hb

theorem two_five [CharZero k] [CharZero D] [IsAlgClosed k]
    (h : CurveField k D) (hw : Nat.card (inertia F w) = 2)
    (hu : Nat.card (inertia F u) = 5) (hg : 2 ≤ gapGenus k D) :
    181 ≤ gapGenus k D := by
  have hc : Nat.card (Deck F) = 2520 := (Nat.card_congr π.symm.toEquiv).trans order_A7
  have h₁ := sheet_card (F:=F) w
  have h₂ := sheet_card (F:=F) u
  rw [hc,hw] at h₁
  rw [hc,hu] at h₂
  have h₃ := sheet_prime π (by decide : Nat.Prime 2) hw score_two
  have h₄ := sheet_prime π (by decide : Nat.Prime 5) hu score_five
  have ht := upper π h hg (sheet F w ∪ sheet F u)
  have ha : Disjoint (sheet F w) (sheet F u) := disjoint_sheet (by omega)
  rw [sum_union ha] at ht
  norm_num at h₃ h₄
  omega

end Septic.CurveIndex
