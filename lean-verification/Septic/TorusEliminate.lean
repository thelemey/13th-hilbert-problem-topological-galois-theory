import Septic.TorusExtension

/-! Записка 57. §2. Исключение радикалов из инвариантного многочлена без перехода к полю дробей. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}

theorem quadratic_step {s : Set Ω} {z u : Ω} (hs : z^2 ∈ Algebra.adjoin k s)
    (hu : u ∈ Algebra.adjoin k (insert z s)) :
    ∃ a ∈ Algebra.adjoin k s, ∃ b ∈ Algebra.adjoin k s, u = a + b*z := by
  let R := Algebra.adjoin k s
  refine Algebra.adjoin_induction (p:=fun w _ => ∃ a ∈ R, ∃ b ∈ R, w = a+b*z)
    ?_ ?_ ?_ ?_ hu
  · rintro w (rfl|hw)
    · exact ⟨0,R.zero_mem,1,R.one_mem,by simp⟩
    exact ⟨w,Algebra.subset_adjoin hw,0,R.zero_mem,by simp⟩
  · intro c
    exact ⟨_,R.algebraMap_mem c,0,R.zero_mem,by simp⟩
  · rintro _ _ _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨a+c,add_mem ha hc,b+d,add_mem hb hd,by ring⟩
  rintro _ _ _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
  exact ⟨a*c+b*d*z^2,add_mem (mul_mem ha hc) (mul_mem (mul_mem hb hd) hs),
    a*d+b*c,add_mem (mul_mem ha hd) (mul_mem hb hc),by ring⟩

theorem eliminate_one [CharZero Ω] {s : Set Ω} {z u : Ω} (σ : Ω ≃ₐ[k] Ω)
    (hf : ∀ a ∈ s, σ a = a) (hz : σ z = -z) (hs : z^2 ∈ Algebra.adjoin k s)
    (hu : u ∈ Algebra.adjoin k (insert z s)) (he : σ u = u) : u ∈ Algebra.adjoin k s := by
  have hh (a) (ha : a ∈ Algebra.adjoin k s) : σ a = a := by
    refine Algebra.adjoin_induction (p:=fun a _ => σ a = a) hf σ.commutes ?_ ?_ ha
    · intro a b _ _ h h'
      rw [map_add,h,h']
    intro a b _ _ h h'
    rw [map_mul,h,h']
  obtain ⟨a,ha,b,hb,rfl⟩ := quadratic_step hs hu
  rw [map_add,map_mul,hz,hh a ha,hh b hb] at he
  have h : b*z = 0 := by linear_combination (-1/2)*he
  rwa [h,add_zero]

def FlipsOver (k : Type) [Field k] [Algebra k Ω] (y : Fin n → Ω) (u : Ω) : Prop :=
  ∀ i, ∃ σ : Ω ≃ₐ[k] Ω, σ (y i) = -y i ∧ (∀ j, j ≠ i → σ (y j) = y j) ∧ σ u = u

theorem eliminate [CharZero Ω] (hy : ∀ i, y i ^ 2 = x i) {u : Ω}
    (hu : u ∈ Algebra.adjoin k (Set.range y)) (hf : FlipsOver k y u) :
    u ∈ Algebra.adjoin k (Set.range x) := by
  have hh (s : Finset (Fin n)) (h : u ∈ Algebra.adjoin k (Set.range x ∪ y '' ↑s)) :
      u ∈ Algebra.adjoin k (Set.range x) := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | @insert i s hi ih =>
      rw [coe_insert,Set.image_insert_eq,Set.union_insert] at h
      obtain ⟨σ,hσ,hj,he⟩ := hf i
      refine ih (eliminate_one σ ?_ hσ ?_ h he)
      · rintro _ (⟨j,rfl⟩|⟨j,hj',rfl⟩)
        · rw [← hy,map_pow]
          by_cases hji : j = i
          · rw [hji,hσ,neg_sq]
          rw [hj _ hji]
        exact hj j (fun e => hi (e ▸ (show j ∈ s from hj')))
      rw [hy]
      exact Algebra.subset_adjoin (Or.inl (Set.mem_range_self i))
  refine hh univ (Algebra.adjoin_mono ?_ hu)
  rintro _ ⟨i,rfl⟩
  exact Or.inr ⟨i,mem_univ i,rfl⟩

end Septic.Torus
