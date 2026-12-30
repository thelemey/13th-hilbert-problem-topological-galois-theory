import Mathlib.Data.Multiset.Sort
import Mathlib.Combinatorics.Enumerative.Partition
import Mathlib.Data.Nat.Factorial.Basic

/-! Записка 58. §§7–9. Все диаграммы Юнга данного размера с доказательством полноты. -/
namespace Septic.Price
variable {n cap fuel : ℕ} {p : List ℕ}

/-- Первые два параметра ограничивают число строк и длину верхней строки. -/
def shapes : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, n => if n = 0 then [[]] else []
  | t+1, c, n => if n = 0 then [[]] else
    (List.range (min c n)).flatMap fun i =>
      (shapes t (i+1) (n-(i+1))).map fun l => (i+1)::l

theorem mem_shapes (hf : n ≤ fuel) (hs : p.sum = n) (hp : p.Pairwise (· ≥ ·))
    (ha : ∀ a ∈ p, 1 ≤ a ∧ a ≤ cap) : p ∈ shapes fuel cap n := by
  induction p generalizing fuel cap n with
  | nil =>
    simp at hs
    cases fuel <;> simp [shapes,← hs]
  | cons a l ih =>
    rw [List.sum_cons] at hs
    rw [List.pairwise_cons] at hp
    rw [List.forall_mem_cons] at ha
    obtain ⟨⟨h₀,h₁⟩,h₂⟩ := ha
    obtain _|t := fuel
    · omega
    rw [shapes,if_neg (show n ≠ 0 by omega)]
    have hi : a-1 ∈ List.range (min cap n) := List.mem_range.mpr (by omega)
    refine List.mem_flatMap.mpr ⟨a-1,hi,?_⟩
    rw [Nat.sub_add_cancel h₀]
    exact List.mem_map.mpr ⟨l,ih (by omega) (by omega) hp.2
      (fun e h => ⟨(h₂ e h).1,hp.1 e h⟩),rfl⟩

theorem shapes_valid (hm : p ∈ shapes fuel cap n) :
    p.sum = n ∧ p.Pairwise (· ≥ ·) ∧ ∀ a ∈ p, 1 ≤ a ∧ a ≤ cap := by
  induction fuel generalizing p cap n with
  | zero =>
    by_cases h : n = 0
    · simp [shapes,h] at hm
      simp [hm,h]
    simp [shapes,h] at hm
  | succ t ih =>
    by_cases h : n = 0
    · simp [shapes,h] at hm
      simp [hm,h]
    rw [shapes,if_neg h] at hm
    obtain ⟨i,hi,hl⟩ := List.mem_flatMap.mp hm
    obtain ⟨l,hmem,rfl⟩ := List.mem_map.mp hl
    have hh := List.mem_range.mp hi
    obtain ⟨hs,hp,ha⟩ := ih hmem
    rw [List.sum_cons,List.pairwise_cons,List.forall_mem_cons]
    refine ⟨by omega,⟨fun a he => (ha a he).2,hp⟩,⟨by omega,by omega⟩,?_⟩
    exact fun a he => ⟨(ha a he).1,(ha a he).2.trans (by omega)⟩

theorem partition_shape (μ : n.Partition) : μ.parts.sort (· ≥ ·) ∈ shapes n n n := by
  refine mem_shapes le_rfl ?_ (Multiset.sort_sorted _ _) ?_
  · have hs := μ.parts_sum
    rw [← Multiset.sort_eq (· ≥ ·) μ.parts] at hs
    exact hs
  intro a ha
  have hm := (Multiset.mem_sort (· ≥ ·)).mp ha
  exact ⟨μ.parts_pos hm,(Multiset.le_sum_of_mem hm).trans_eq μ.parts_sum⟩

end Septic.Price
