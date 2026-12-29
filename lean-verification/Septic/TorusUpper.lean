import Septic.TorusBlock

/-! Записка 57. §2. Группировка радикалов при любом распределении числа аргументов между шагами. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)
variable {E F : IntermediateField k Ω} {d : ℕ} [CharZero Ω]

def Dominates (K L : IntermediateField k Ω) (u : List ℕ) : Prop :=
  ∃ E, Route K E u ∧ L ≤ E

include hi hy

theorem distribute (he : ∀ i, x i ∈ E) (s : Finset (Fin n)) (u : List ℕ)
    (hu : s.card ≤ u.sum) : ∃ F, Route E F u ∧ ∀ i ∈ s, y i ∈ F := by
  induction u generalizing E s with
  | nil =>
    have hh : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hu)
    exact ⟨E,.nil _,by simp [hh]⟩
  | cons d u ih =>
    obtain ⟨r,hr,hc⟩ := exists_subset_card_eq (min_le_left s.card d)
    obtain ⟨F,hm,hf⟩ := subblock hi hy he r (hc.le.trans (min_le_right _ _))
    have hh : (s \ r).card ≤ u.sum := by
      rw [card_sdiff_of_subset hr,hc]
      rw [List.sum_cons] at hu
      omega
    obtain ⟨G,ht,hg⟩ := ih (fun i => hm.le (he i)) _ hh
    refine ⟨G,.cons hm ht,fun i his => ?_⟩
    by_cases hir : i ∈ r
    · exact ht.le (hf i hir)
    exact hg i (mem_sdiff.mpr ⟨his,hir⟩)

theorem upper (u : List ℕ) (hu : n ≤ u.sum) :
    Dominates (generated k x) (generated k y) u := by
  have he (i) : x i ∈ generated k x := subset_adjoin k _ (Set.mem_range_self i)
  obtain ⟨F,ht,hf⟩ := distribute hi hy he univ u (by simpa using hu)
  exact ⟨F,ht,adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun i => hf i (mem_univ i))⟩

theorem uniform_upper (d s : ℕ) (hu : n ≤ s*d) :
    Dominates (generated k x) (generated k y) (List.replicate s d) := by
  apply upper hi hy
  simpa [List.sum_replicate] using hu

theorem one_argument : ∃ F, Bounded (generated k x) F 1 ∧ generated k y ≤ F := by
  obtain ⟨F,ht,hf⟩ := uniform_upper hi hy 1 n (by simp)
  refine ⟨F,⟨_,?_,ht⟩,hf⟩
  intro i h
  exact (List.eq_of_mem_replicate h).le

end Septic.Torus
