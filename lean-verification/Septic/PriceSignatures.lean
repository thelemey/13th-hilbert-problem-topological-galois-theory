import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Nat.GCD.Basic

/-! Записка 58. §9. Полнота перебора неубывающих сигнатур, НОК и сумма дефектов. -/
namespace Septic.Price
variable {b h r g g₀ d t : ℕ} {es os fs : List ℕ}

def joinOrders : List ℕ → ℕ
  | [] => 1
  | e :: l => Nat.lcm e (joinOrders l)

theorem joinOrders_dvd : joinOrders es ∣ d ↔ ∀ e ∈ es, e ∣ d := by
  induction es with
  | nil => simp [joinOrders]
  | cons e l ih =>
    rw [joinOrders,List.forall_mem_cons,← ih]
    exact ⟨fun h => ⟨(Nat.dvd_lcm_left _ _).trans h,(Nat.dvd_lcm_right _ _).trans h⟩,
      fun h => Nat.lcm_dvd h.1 h.2⟩

theorem joinOrders_perm (hp : es.Perm fs) : joinOrders es = joinOrders fs := by
  apply Nat.dvd_antisymm
  · exact joinOrders_dvd.mpr fun e he =>
      joinOrders_dvd.mp (dvd_refl (joinOrders fs)) _ (hp.mem_iff.mp he)
  exact joinOrders_dvd.mpr fun e he =>
    joinOrders_dvd.mp (dvd_refl (joinOrders es)) _ (hp.mem_iff.mpr he)

def defects (b : ℕ) (es : List ℕ) := (es.map fun e => b - b/e).sum

theorem defects_perm (b : ℕ) (hp : es.Perm fs) : defects b es = defects b fs :=
  (hp.map (fun e => b - b/e)).sum_eq

def signatures (os : List ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | t+1, a => (os.filter fun e => a ≤ e).flatMap fun e =>
      (signatures os t e).map (fun l => e :: l)

theorem mem_signatures (he : ∀ e ∈ es, e ∈ os) (hp : es.Pairwise (· ≤ ·))
    (hl : ∀ e ∈ es, d ≤ e) : es ∈ signatures os es.length d := by
  induction es generalizing d with
  | nil => simp [signatures]
  | cons a l ih =>
    rw [List.pairwise_cons] at hp
    rw [List.length_cons,signatures]
    refine List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr
      ⟨he a List.mem_cons_self,decide_eq_true (hl a List.mem_cons_self)⟩,?_⟩
    exact List.mem_map.mpr ⟨l,ih (fun e h => he e (List.mem_cons_of_mem _ h)) hp.2 hp.1,rfl⟩

def shortLists (os : List ℕ) := signatures os 3 0 ++ signatures os 4 0

theorem short_complete (he : ∀ e ∈ es, e ∈ os) (ht : es.length = 3 ∨ es.length = 4) :
    ∃ fs ∈ shortLists os, fs.Perm es := by
  have hp := List.mergeSort_perm es (fun a b => decide (a ≤ b))
  have hs := mem_signatures (os:=os)
    (fun e h => he e (hp.mem_iff.mp h)) (List.sorted_mergeSort' (· ≤ ·) es)
    (fun e _ => Nat.zero_le e)
  rw [hp.length_eq] at hs
  refine ⟨_,List.mem_append.mpr ?_,hp⟩
  rcases ht with h|h
  · rw [h] at hs;exact Or.inl hs
  rw [h] at hs;exact Or.inr hs

theorem signatures_valid {u : ℕ} (hm : es ∈ signatures os t u) :
    es.length = t ∧ ∀ e ∈ es, e ∈ os := by
  induction t generalizing es u with
  | zero =>
    simp [signatures] at hm
    simp [hm]
  | succ t ih =>
    rw [signatures] at hm
    obtain ⟨a,ha,hl⟩ := List.mem_flatMap.mp hm
    obtain ⟨l,hmem,rfl⟩ := List.mem_map.mp hl
    obtain ⟨ht,hh⟩ := ih hmem
    rw [List.length_cons,ht,List.forall_mem_cons]
    exact ⟨rfl,(List.mem_filter.mp ha).1,hh⟩

end Septic.Price
