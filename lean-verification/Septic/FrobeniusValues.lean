import Septic.NinetyParameter
import Mathlib.Algebra.Field.ZMod

/-! Записка 54. §§3–5. Выбор параметра, таблица значений и подсчёт пар и корней единицы над полем из 17 элементов. -/
namespace Septic.Frobenius
open Finset Ninety

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17

def reduced (t : F) : F := Ninety.f 14 t

theorem reduction :
    (2:F)^2 = 21 ∧ (9:F)*14 = 3+2*2 ∧ (9:F) ≠ 0 ∧ Parameter (14:F) := by
  unfold Parameter
  decide +kernel

theorem values :
    (List.finRange 17).map (fun i => reduced i) =
      [0,0,12,6,12,15,16,12,5,14,13,7,16,9,0,8,8] := by
  decide +kernel

theorem critical :
    (∀ t : F, q 14 t = 7*(t^2-3*t+8)) ∧ (∀ t : F, t^2-3*t+8 ≠ 0) ∧
    (∀ t : F, 13*t^2 ≠ 14) := by
  decide +kernel

def pairs : Finset (F × F) :=
  univ.filter (fun p => p.1 ≠ p.2 ∧ reduced p.1 = reduced p.2)

def exceptional : Finset (F × F) := {(0,1),(1,0)}

def otherRoots (e : ℕ) : Finset F := univ.filter (fun z => z^e = 1 ∧ z ≠ 1)

set_option maxHeartbeats 800000 in
theorem pair_count : pairs.card = 16 := by decide +kernel

theorem regular_count : (pairs \ exceptional).card = 14 := by
  rw [card_sdiff_of_subset (show exceptional ⊆ pairs by
    simp only [exceptional,insert_subset_iff,singleton_subset_iff];decide +kernel),pair_count]
  decide +kernel

theorem diagonal :
    (otherRoots 4).card = 3 ∧ (otherRoots 2).card = 1 ∧ (otherRoots 7).card = 0 := by
  decide +kernel

theorem local_count :
    (pairs \ exceptional).card + (otherRoots 4).card + (otherRoots 2).card +
      (otherRoots 7).card = 18 := by
  rw [regular_count,diagonal.1,diagonal.2.1,diagonal.2.2]

end Septic.Frobenius
