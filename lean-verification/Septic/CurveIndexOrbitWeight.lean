import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.SetTheory.Cardinal.Finite

/-! Записка 04. §4. Ограничение суммы порядков на орбите. -/
namespace Septic.CurveIndex
open Finset MulAction
open scoped Classical
variable {G X : Type} [Group G] [Fintype G] [MulAction G X] {H : Subgroup G}

theorem orbit_weight (G : Type) [Group G] [Fintype G] [MulAction G X]
    (x : X) (f : X → ℕ) {T : Finset X} (ht : ∀ y, 0 < f y → y ∈ T) :
    (∑ g : G, f (g • x)) ≤ Nat.card (stabilizer G x) * ∑ y ∈ T, f y := by
  let O := orbit G x
  letI : Finite O := Finite.finite_mulAction_orbit x
  letI : Fintype O := Fintype.ofFinite _
  letI : Fintype (stabilizer G x) := Fintype.ofFinite _
  let e : G ≃ O × stabilizer G x := (orbitProdStabilizerEquivGroup G x).symm
  have he (g : G) : (e g).1.val = g • x := rfl
  have he' : (∑ g : G, f (g • x)) = ∑ p : O × stabilizer G x, f p.1.val :=
    (sum_congr rfl fun g _ => congrArg f (he g).symm).trans
      (Equiv.sum_comp e (fun p => f p.1.val))
  rw [he',Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← mul_sum,
    Nat.card_eq_fintype_card (α:=stabilizer G x)]
  apply Nat.mul_le_mul_left
  let j : O ↪ X := ⟨Subtype.val,Subtype.val_injective⟩
  have hb : ∑ y ∈ (univ.map j ∪ T), f y = ∑ y ∈ T, f y := by
    symm
    apply sum_subset (subset_union_right)
    intro y _ hy
    exact Nat.eq_zero_of_not_pos fun h => hy (ht _ h)
  rw [← hb]
  have hl := sum_le_sum_of_subset_of_nonneg (f:=f)
    (show univ.map j ⊆ univ.map j ∪ T from subset_union_left) (fun _ _ _ => Nat.zero_le _)
  rw [sum_map] at hl
  exact hl

end Septic.CurveIndex
