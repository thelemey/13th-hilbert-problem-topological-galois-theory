import Septic.MotionsNormalize

/-! Записка 61. §6. Достижение верхней границы над тем же полем корней явной подстановкой. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {i j : Fin n} {y : Fin n → M}
open Finset IntermediateField
variable {d : ℕ} {s : Finset (Fin n)}

theorem free_entries (k : Type) [Field k] [Algebra k M] (y : Fin n → M)
    (h : ∀ i ∈ s, y i = 0 ∨ y i = 1) :
    rank k y ≤ n-s.card := by
  let t := univ \ s
  let v : t → M := fun l => y l.val
  have he : adjoin k (Set.range y) ≤ adjoin k (Set.range v) := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨l,rfl⟩
    by_cases hl : l ∈ s
    · rcases h l hl with hz|ho
      · rw [hz];exact zero_mem _
      rw [ho];exact one_mem _
    exact subset_adjoin k _ ⟨⟨l,mem_sdiff.mpr ⟨mem_univ _,hl⟩⟩,rfl⟩
  have ht := (trdeg_le_of_injective (inclusion he) (inclusion he).injective).trans
    (trdeg_generators k v)
  rw [← cast_rank,Cardinal.mk_fintype,Fintype.card_coe,Nat.cast_le] at ht
  rwa [show t = univ \ s from rfl,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin] at ht

theorem realize (k : Type) [Field k] [Algebra k M] (hi : Function.Injective x)
    (hd : 0 < d) (hl : d < n) :
    ∃ P : M[X], P.natDegree = d ∧ rank k (values x P) ≤ n-1-d ∧
      ∃ i j, values x P i = 0 ∧ values x P j = 1 := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show d ≤ (univ : Finset (Fin n)).card by rw [card_univ,Fintype.card_fin];exact hl.le)
  obtain ⟨i,hi'⟩ := card_pos.mp (hs.symm ▸ hd : 0 < s.card)
  let A := ∏ l ∈ s, (X - C (x l))
  have ha : A.natDegree = d := (natDegree_finset_prod_X_sub_C_eq_card s x).trans hs
  have hz (l) (hl : l ∈ s) : values x A l = 0 := by
    rw [values,show A = ∏ r ∈ s, (X - C (x r)) from rfl,eval_prod]
    exact prod_eq_zero hl (by simp)
  obtain ⟨j,hj⟩ := two_values hi (P:=A) (by rwa [ha]) (by rwa [ha]) i
  have hj' : j ∉ s := fun he => hj ((hz j he).trans (hz i hi').symm)
  refine ⟨normalize x A i j,(normalize_degree hj).trans ha,?_⟩
  rw [normalize_values]
  have h₀ (l) (hl : l ∈ s) : normed (values x A) i j l = 0 := by
    rw [normed,hz l hl,hz i hi',sub_self,zero_div]
  have h₁ : normed (values x A) i j j = 1 := div_self (sub_ne_zero.mpr hj)
  refine ⟨?_,i,j,h₀ i hi',h₁⟩
  have hh : ∀ l ∈ insert j s, normed (values x A) i j l = 0 ∨
      normed (values x A) i j l = 1 := by
    intro l hl
    rcases mem_insert.mp hl with rfl|hs'
    · exact Or.inr h₁
    exact Or.inl (h₀ l hs')
  have ht := free_entries k _ hh
  rw [card_insert_of_notMem hj',hs] at ht
  omega

end Septic.Motions
