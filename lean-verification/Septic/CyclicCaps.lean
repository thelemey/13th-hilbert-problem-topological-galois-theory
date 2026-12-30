import Septic.CyclicOrbit
import Septic.PriceCycleOrders
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-! Записка 34, §4. Проверка списков порядков и оценок
централизаторов по всем разбиениям 7 и 8. -/
namespace Septic.CyclicTarget
open Price Equiv Equiv.Perm Subgroup
open scoped Classical

def centralSize (n : ℕ) (s : Multiset ℕ) :=
  (n - s.sum).factorial * s.prod * ∏ i ∈ s.toFinset, (s.count i).factorial

def factor (n : ℕ) (a : Bool) (s : Multiset ℕ) :=
  if a = true ∧ s.sum+1 < n then 2 else 1

def certify (B : Bounds) (n : ℕ) (a : Bool) :=
  (shapes n n n).all fun p =>
    let s := cycles p
    let d := joinOrders s
    if (a = true → evenShape p) ∧ d ≠ 1 then
      decide (d ∈ B.orders ∧ Nat.totient d * centralSize n s ≤ factor n a s * B.cap d)
    else true

set_option maxHeartbeats 1400000 in
theorem cert7 : certify limits7 7 true = true := by decide +kernel

set_option maxHeartbeats 1400000 in
theorem certS : certify limitsS 7 false = true := by decide +kernel

set_option maxHeartbeats 1400000 in
theorem cert8 : certify limits8 8 true = true := by decide +kernel

variable {n : ℕ} {a : Bool} {B : Bounds}

theorem symmetric_check (hv : certify B n a = true)
    (g : Perm (Fin n)) (hg : g ≠ 1) (hs : a = true → sign g = 1) :
    orderOf g ∈ B.orders ∧
    Nat.totient (orderOf g) * Nat.card (centralizer ({g} : Set (Perm (Fin n)))) ≤
      factor n a g.cycleType * B.cap (orderOf g) := by
  let p := g.partition.parts.sort (· ≥ ·)
  have hp : p ∈ shapes n n n := by
    have hh := partition_shape g.partition
    change p ∈ shapes (Fintype.card (Fin n)) (Fintype.card (Fin n)) (Fintype.card (Fin n)) at hh
    rwa [Fintype.card_fin] at hh
  have hc : (cycles p : Multiset ℕ) = g.cycleType := by
    change (p : Multiset ℕ).filter (fun e => 2 ≤ e) = _
    rw [show (p : Multiset ℕ) = g.partition.parts from Multiset.sort_eq _ _,
      Perm.filter_parts_partition_eq_cycleType]
  have he : a = true → evenShape p := by
    intro ha
    have h := hs ha
    rw [sign_of_cycleType,← hc] at h
    exact h
  have hd : joinOrders (cycles p) = orderOf g := by rw [list_lcm,hc,lcm_cycleType]
  have hn : joinOrders (cycles p) ≠ 1 := by rw [hd]; exact mt orderOf_eq_one_iff.mp hg
  have ha := List.all_eq_true.mp hv p hp
  dsimp only at ha
  rw [if_pos ⟨he,hn⟩,decide_eq_true_eq,hd,hc] at ha
  rw [nat_card_centralizer,Fintype.card_fin]
  exact ha

theorem alt_bound (g : alternatingGroup (Fin n)) :
    factor n true g.val.cycleType * Nat.card (centralizer ({g} : Set (alternatingGroup (Fin n)))) ≤
      Nat.card (centralizer ({g.val} : Set (Perm (Fin n)))) := by
  let K := alternatingGroup (Fin n)
  let H := (centralizer ({g} : Set K)).map K.subtype
  let C := centralizer ({g.val} : Set (Perm (Fin n)))
  have hh : Nat.card H = Nat.card (centralizer ({g} : Set K)) :=
    card_map_of_injective K.subtype_injective
  have hl : H ≤ C := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
      (mem_centralizer_singleton_iff.mp hx))
  rw [← hh]
  unfold factor
  split
  next h =>
    have hn : H.subgroupOf C ≠ ⊤ := by
      intro hz
      have hk : C ≤ alternatingGroup (Fin n) := by
        intro x hx
        obtain ⟨u,_,rfl⟩ := subgroupOf_eq_top.mp hz hx
        exact u.property
      have := card_le_of_centralizer_le_alternating hk
      rw [Fintype.card_fin] at this
      exact h.2.not_ge this
    have hi := one_lt_index_of_ne_top hn
    have he := (H.subgroupOf C).index_mul_card
    rw [Nat.card_congr (subgroupOfEquivOfLe hl).toEquiv] at he
    exact (Nat.mul_le_mul_right _ (show 2 ≤ (H.subgroupOf C).index from hi)).trans he.le
  rw [one_mul]
  exact card_le_of_le hl

def Valid (B : Bounds) (G : Type) [Group G] : Prop :=
  check B = true ∧ Nat.card G = B.size ∧ Capped B G ∧
    ∀ x : G, x ≠ 1 → orderOf x ∈ B.orders

theorem alternate (hv : certify B n true = true)
    (g : alternatingGroup (Fin n)) (hg : g ≠ 1) :
    orderOf g ∈ B.orders ∧
      Nat.totient (orderOf g) * Nat.card (centralizer ({g} : Set (alternatingGroup (Fin n)))) ≤
        B.cap (orderOf g) := by
  have hh := symmetric_check hv g.val (fun he => hg (Subtype.ext he))
    (fun _ => mem_alternatingGroup.mp g.property)
  rw [Subgroup.orderOf_coe] at hh
  refine ⟨hh.1,?_⟩
  have hb := (Nat.mul_le_mul_left (Nat.totient (orderOf g)) (alt_bound g)).trans hh.2
  rw [mul_left_comm] at hb
  exact Nat.le_of_mul_le_mul_left hb (by unfold factor;split <;> decide)

theorem valid7 : Valid limits7 (alternatingGroup (Fin 7)) := by
  exact ⟨check7,by rw [nat_card_alternatingGroup,Nat.card_fin];decide,
    fun g hg => (alternate cert7 g hg).2,fun g hg => (alternate cert7 g hg).1⟩

theorem valid8 : Valid limits8 (alternatingGroup (Fin 8)) := by
  exact ⟨check8,by rw [nat_card_alternatingGroup,Nat.card_fin];decide,
    fun g hg => (alternate cert8 g hg).2,fun g hg => (alternate cert8 g hg).1⟩

theorem validS : Valid limitsS (Perm (Fin 7)) := by
  have h (g : Perm (Fin 7)) (hg : g ≠ 1) :=
    symmetric_check certS g hg (fun h => by contradiction)
  refine ⟨checkS,by rw [Nat.card_perm,Nat.card_fin];decide,?_,fun g hg => (h g hg).1⟩
  intro g hg
  simpa [factor] using (h g hg).2

end Septic.CyclicTarget
