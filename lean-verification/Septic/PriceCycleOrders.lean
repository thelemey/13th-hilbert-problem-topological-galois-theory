import Septic.PriceShapes
import Septic.PriceSignatures
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Записка 58. §9. Разбиения, чётность перестановок и списки порядков элементов. -/
namespace Septic.Price
open Equiv
variable {n : ℕ} {a : Bool} {p : List ℕ}

def cycles (p : List ℕ) := p.filter fun e => 2 ≤ e

def evenShape (p : List ℕ) : Prop :=
  (-1 : ℤˣ) ^ ((cycles p).sum + (cycles p).length) = 1

instance (p : List ℕ) : Decidable (evenShape p) := by unfold evenShape;infer_instance

def orders (n : ℕ) (a : Bool) :=
  ((shapes n n n).filter (fun p => decide (a = true → evenShape p))).map
    (fun p => joinOrders (cycles p))

theorem list_lcm (p : List ℕ) : joinOrders p = (p : Multiset ℕ).lcm := by
  apply Nat.dvd_antisymm
  · exact joinOrders_dvd.mpr fun _ hm => Multiset.dvd_lcm (Multiset.mem_coe.mpr hm)
  exact Multiset.lcm_dvd.mpr fun _ hm =>
    joinOrders_dvd.mp (dvd_refl _) _ (Multiset.mem_coe.mp hm)

theorem cycle_orders (g : Perm (Fin n)) (he : a = true → Perm.sign g = 1) :
    orderOf g ∈ orders n a := by
  let p := g.partition.parts.sort (· ≥ ·)
  have hp : p ∈ shapes n n n := by
    have hh := partition_shape g.partition
    change p ∈ shapes (Fintype.card (Fin n)) (Fintype.card (Fin n)) (Fintype.card (Fin n)) at hh
    rwa [Fintype.card_fin] at hh
  have hc : (cycles p : Multiset ℕ) = g.cycleType := by
    change (p : Multiset ℕ).filter (fun e => 2 ≤ e) = _
    rw [show (p : Multiset ℕ) = g.partition.parts from Multiset.sort_eq _ _,
      Perm.filter_parts_partition_eq_cycleType]
  have hs : a = true → evenShape p := by
    intro ha
    have hy := he ha
    rw [Perm.sign_of_cycleType,← hc] at hy
    exact hy
  exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true hs⟩,
    by rw [list_lcm,hc,Perm.lcm_cycleType]⟩

set_option maxHeartbeats 600000 in
theorem order_lists :
    (orders 5 false).toFinset = {1,2,3,4,5,6} ∧
    (orders 6 true).toFinset = {1,2,3,4,5} ∧
    (orders 6 false).toFinset = {1,2,3,4,5,6} ∧
    (orders 7 true).toFinset = {1,2,3,4,5,6,7} ∧
    (orders 7 false).toFinset = {1,2,3,4,5,6,7,10,12} := by decide +kernel

theorem order_in {L : List ℕ} (ht : (orders n a).toFinset = insert 1 L.toFinset)
    {g : Perm (Fin n)} (he : a = true → Perm.sign g = 1) (hg : g ≠ 1) :
    orderOf g ∈ L := by
  have hm := List.mem_toFinset.mpr (cycle_orders g he)
  rw [ht,Finset.mem_insert,List.mem_toFinset] at hm
  exact hm.resolve_left (fun hh => hg (orderOf_eq_one_iff.mp hh))

end Septic.Price
