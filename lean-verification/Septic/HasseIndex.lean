import Septic.HasseRectangles
import Septic.HasseMinorFormula
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Записка 55. §4. Индексы базиса с заданной внешней степенью и положительным показателем ниже веса. -/
namespace Septic.HasseWitt
open Finset
variable {n : ℕ} {four : Bool} {data offset sets lookup : ℕ}

def basisSet (four : Bool) : Finset (Σ _ : Finset ℕ, ℕ) :=
  ((Icc 1 6).powersetCard (exteriorSize four)).sigma fun I => Ico 1 (∑ i ∈ I, i)

theorem mem_basisSet (I : Finset ℕ) (a : ℕ) :
    (⟨I,a⟩ : Σ _ : Finset ℕ, ℕ) ∈ basisSet four ↔
      (I ⊆ Icc 1 6 ∧ I.card = exteriorSize four) ∧ (1 ≤ a ∧ a < ∑ i ∈ I, i) := by
  rw [basisSet,mem_sigma,mem_powersetCard,mem_Ico]

def column (four : Bool) (x : ℕ) (i : Fin (exteriorSize four)) := slot x i.val

def selected (four : Bool) (x : ℕ) := univ.image (column four x)

def basisCheck (four : Bool) (offset sets : ℕ) :=
  check (fun j =>
    let x := subCode sets j
    decide ((∀ i, column four x i ∈ Icc 1 6) ∧
      (∀ a b, a < b → column four x a < column four x b) ∧
      (len offset j + 1 = ∑ i ∈ selected four x, i)) &&
    check (fun i => decide (selected four x = selected four (subCode sets i) → j = i)) 15) 15

theorem basis_spec (h : basisCheck four offset sets = true) {j : ℕ} (hj : j < 15) :
    let x := subCode sets j
    (selected four x ⊆ Icc 1 6 ∧ (selected four x).card = exteriorSize four) ∧
    StrictMono (column four x) ∧ len offset j + 1 = ∑ i ∈ selected four x, i := by
  have ha := (check_iff _ _).mp h _ hj
  rw [Bool.and_eq_true] at ha
  obtain ⟨hb,hc,hd⟩ := of_decide_eq_true ha.1
  have hm : StrictMono (column four (subCode sets j)) := fun {a b} => hc a b
  refine ⟨⟨?_,?_⟩,hm,hd⟩
  · intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact hb a
  rw [selected,card_image_of_injective _ hm.injective,card_univ,Fintype.card_fin]

theorem basis_unique (h : basisCheck four offset sets = true) {i j : ℕ} (hi : i < 15)
    (hj : j < 15) (he : selected four (subCode sets i) = selected four (subCode sets j)) :
    i = j := by
  have ha := (check_iff _ _).mp h _ hi
  rw [Bool.and_eq_true] at ha
  exact of_decide_eq_true ((check_iff _ _).mp ha.2 _ hj) he

theorem basis_card (four : Bool) :
    (basisSet four).card = if four then 195 else 90 := by
  rw [basisSet,card_sigma]
  cases four <;> decide +kernel

end Septic.HasseWitt
