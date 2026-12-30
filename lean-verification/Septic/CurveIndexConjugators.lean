import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Записка 04. §6. Нижняя оценка числа сопрягающих элементов и суммы кратностей. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {G P : Type} [Group G] [Fintype G] [Fintype P]
    {t a b : G} {s : Finset G} {m r : ℕ}

noncomputable def conjFiber (t a : G) : Finset G := univ.filter (fun g => g⁻¹ * t * g = a)

theorem mem_conjFiber {g : G} : g ∈ conjFiber t a ↔ g⁻¹ * t * g = a := by
  simp [conjFiber]

theorem conjFiber_le (t : G) (h : IsConj a b) :
    (conjFiber t a).card ≤ (conjFiber t b).card := by
  obtain ⟨x,rfl⟩ := isConj_iff.mp h
  apply card_le_card_of_injOn (fun g => g * x⁻¹) _ (fun _ _ _ _ he => mul_right_cancel he)
  intro g hg
  have hh := mem_conjFiber.mp hg
  apply mem_conjFiber.mpr
  rw [mul_inv_rev,inv_inv,← hh]
  simp only [mul_assoc]

theorem many_conjugators (t : G) (hs : ∀ g : G, g⁻¹ * t * g ∈ s)
    (ht : ∀ x ∈ s, IsConj x a) :
    Nat.card G ≤ s.card * (conjFiber t a).card := by
  have hh : univ ⊆ s.biUnion (conjFiber t) :=
    fun g _ => mem_biUnion.mpr ⟨_,hs g,mem_conjFiber.mpr rfl⟩
  have hl := (card_le_card hh).trans (card_biUnion_le.trans
    (sum_le_sum (fun x hx => conjFiber_le t (ht x hx))))
  simpa only [Nat.card_eq_fintype_card,card_univ,sum_const,smul_eq_mul] using hl

theorem conjugate_sum {u : P → G} (hu : Function.Injective u)
    (ht : ∀ p, m ≤ (conjFiber t (u p)).card)
    (n : G → ℕ) (hn : ∀ p g, g⁻¹ * t * g = u p → r ≤ n g) :
    Fintype.card P * (m * r) ≤ ∑ g, n g := by
  let R (p : P) := conjFiber t (u p)
  have hd : (univ : Finset P).toSet.PairwiseDisjoint R :=
    fun _ _ _ _ h => disjoint_left.mpr fun _ h₁ h₂ =>
      h (hu ((mem_conjFiber.mp h₁).symm.trans (mem_conjFiber.mp h₂)))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=n)
    (subset_univ (univ.biUnion R)) (fun _ _ _ => Nat.zero_le _))
  rw [sum_biUnion hd,← card_univ,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p _
  refine (Nat.mul_le_mul_right _ (ht p)).trans ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun g hg => hn p g (mem_conjFiber.mp hg)

end Septic.CurveIndex
