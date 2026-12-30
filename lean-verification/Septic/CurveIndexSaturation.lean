import Septic.CurveIndexBranchOrbit

/-! Записка 04. §6. Равенство в формуле Римана–Гурвица исчерпывает ветвление. -/
namespace Septic.CurveIndex
open Finset Module IntermediateField Price Ninety Pic MulAction
open scoped Classical WithZero IntermediateField Septic.Ninety
variable {k D : Type} [Field k] [Field D] [Algebra k D]
    {F : IntermediateField k D} {w u : Point k D}
    {m e i j : ℕ} {S T : Finset (Point k D)}
open Threshold
variable {v : Point k D}

theorem exhausted [CharZero k] [CharZero D] [IsAlgClosed k]
    [FiniteDimensional F D] [IsGalois F D] (h : CurveField k D)
    (hs : (∑ y ∈ S, excess F y) = 2 * (gapGenus k D:ℤ) - 2 + 2 * finrank F D)
    (hw : w ∉ S) : Nat.card (orbit (Deck F) w) = Nat.card (Deck F) := by
  obtain ⟨_,_,r⟩ := ramification (D:=F) h (base_curve h)
  have he := r.sum_le (insert w S)
  rw [sum_insert hw,hs] at he
  have hn := excess_nonneg (D:=F) w
  unfold excess at he hn
  have hc : Nat.card (inertia F w) = 1 := by omega
  simpa only [hc,mul_one] using orbit_card F w

variable [Finite (Deck F)]

theorem sheet_excess (F : IntermediateField k D) [Finite (Deck F)] (w : Point k D) :
    (∑ y ∈ sheet F w, excess F y) =
      (Nat.card (Deck F):ℤ) - (sheet F w).card := by
  have hh (y) (hy : y ∈ sheet F w) :
      excess F y = (Nat.card (inertia F w):ℤ) - 1 := by rw [excess,sheet_order hy]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,mul_sub,mul_one,← Nat.cast_mul,sheet_card]

theorem sheet_size (hw : Nat.card (inertia F w) = e) :
    (sheet F w).card = Nat.card (Deck F) / e := by
  have hp : 0 < Nat.card (inertia F w) := Nat.card_pos
  rw [← hw,← sheet_card (F:=F) w,Nat.mul_div_cancel _ hp]

theorem union_three (a : Point k D → ℤ)
    (hw : Nat.card (inertia F w) = e) (hu : Nat.card (inertia F u) = i)
    (hv : Nat.card (inertia F v) = j) (h₁ : e < i) (h₂ : i < j) :
    (∑ y ∈ sheet F w ∪ sheet F u ∪ sheet F v, a y) =
      (∑ y ∈ sheet F w, a y) + (∑ y ∈ sheet F u, a y) + (∑ y ∈ sheet F v, a y) := by
  have ha : Disjoint (sheet F w ∪ sheet F u) (sheet F v) :=
    disjoint_union_left.mpr ⟨disjoint_sheet (by omega),disjoint_sheet (by omega)⟩
  have hb : Disjoint (sheet F w) (sheet F u) := disjoint_sheet (by omega)
  rw [sum_union ha,sum_union hb]

end Septic.CurveIndex
