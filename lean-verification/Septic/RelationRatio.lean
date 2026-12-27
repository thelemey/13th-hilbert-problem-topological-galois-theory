import Septic.RelationPencil

/-! Записка 41, §8. Две связи с одной тройкой правых множителей.
Частное двух множителей выбирается вне поля коэффициентов. -/
namespace Septic
open IntermediateField

variable {E M : Type} [Field E] [Field M] [Algebra E M]
    {p r : Fin 3 → M} {v : Fin 3 → E}

theorem ratio_outside (hp : LinearIndependent E p) (hr : r ≠ 0)
    (he : ∑ i, p i * r i = 0) :
    ∃ i j, i ≠ j ∧ r j ≠ 0 ∧ r i / r j ∉ (⊥ : IntermediateField E M) := by
  obtain ⟨j,hj⟩ : ∃ j, r j ≠ 0 := by
    by_contra! h
    exact hr (funext h)
  by_contra h
  have hh (i : Fin 3) : r i / r j ∈ (⊥ : IntermediateField E M) := by
    by_cases hi : i = j
    · rw [hi,div_self hj]
      exact one_mem _
    · exact by_contra fun hn => h ⟨i,j,hi,hj,hn⟩
  choose c hc using fun i => mem_bot.mp (hh i)
  have hz : ∑ i, c i • p i = 0 := by
    simp only [Algebra.smul_def,hc,div_mul_eq_mul_div]
    simp only [mul_comm (r _) (p _),div_eq_mul_inv,← Finset.sum_mul,he,zero_mul]
  have h0 := Fintype.linearIndependent_iff.mp hp c hz j
  have h1 := hc j
  rw [h0,map_zero,div_self hj] at h1
  exact zero_ne_one h1

theorem third_index {i j : Fin 3} (h : i ≠ j) :
    ∃ l, i ≠ l ∧ j ≠ l ∧ ∀ u : Fin 3 → M, ∑ a, u a = u i + u j + u l := by
  obtain ⟨l,hl,hl'⟩ := (by decide : ∀ i j : Fin 3, ∃ l, i ≠ l ∧ j ≠ l) i j
  have hi : Function.Injective (![i,j,l] : Fin 3 → Fin 3) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [h,hl,hl',h.symm,hl.symm,hl'.symm]
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi)
  refine ⟨l,hl,hl',?_⟩
  intro u
  rw [← Equiv.sum_comp e u,Fin.sum_univ_three]
  rfl

theorem pivot_ne (hp : LinearIndependent E p) (hv : v ≠ 0)
    (hf : ∑ a, algebraMap E M (v a) * r a = 0) {i j l : Fin 3}
    (hil : i ≠ l) (hj : r j ≠ 0)
    (hs : ∀ u : Fin 3 → M, ∑ a, u a = u i + u j + u l) :
    algebraMap E M (v l) * p i - algebraMap E M (v i) * p l ≠ 0 := by
  have hinj : Function.Injective (![i,l] : Fin 2 → Fin 3) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hil,hil.symm]
  have hpair : LinearIndependent E ![p i,p l] := by
    have he : ![p i,p l] = p ∘ ![i,l] := by funext a; fin_cases a <;> rfl
    rw [he]
    exact hp.comp _ hinj
  intro he
  have hh := LinearIndependent.pair_iff.mp hpair (v l) (-v i) (by
    simp only [Algebra.smul_def,map_neg,neg_mul,← sub_eq_add_neg,he])
  have hi := neg_eq_zero.mp hh.2
  rw [hs] at hf
  simp only [hi,hh.1,map_zero,zero_mul,zero_add,add_zero] at hf
  have hj' := (map_eq_zero (algebraMap E M)).mp ((mul_eq_zero.mp hf).resolve_right hj)
  apply hv
  funext a
  by_contra ha
  have he' := hs (fun b => if b = a then 1 else 0)
  have h₁ : i ≠ a := by rintro rfl; exact ha hi
  have h₂ : j ≠ a := by rintro rfl; exact ha hj'
  have h₃ : l ≠ a := by rintro rfl; exact ha hh.1
  simp [h₁,h₂,h₃] at he'

end Septic
