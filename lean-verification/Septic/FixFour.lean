import Septic.FreeCross
import Septic.NormalizeFour

/-! Записка 46. Стабилизатор четырёх меток транзитивен на трёх
оставшихся. В нормированной карте он действует без смены координаты. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : Label → M}
    {a b c d i j : Label} {A : Finset Label}

open Equiv in
theorem fix_four (ha : A.card = 4) (hi : i ∉ A) (hj : j ∉ A) :
    ∃ g : A7, g • i = j ∧ ∀ l ∈ A, g • l = l := by
  by_cases hn : j = i
  · exact ⟨1,by rw [one_smul,hn],fun _ _ => one_smul _ _⟩
  have hh : ((insert i (insert j A))ᶜ).Nonempty := by
    rw [← card_pos,card_compl,card_insert_of_notMem (by simp [Ne.symm hn,hi]),
      card_insert_of_notMem hj,ha]
    decide
  obtain ⟨l,hl⟩ := hh
  simp only [mem_compl,mem_insert,not_or] at hl
  let g : A7 := ⟨swap j i * swap j l, (Perm.isThreeCycle_swap_mul_swap_same hn
    (Ne.symm hl.2.1) (Ne.symm hl.1)).mem_alternatingGroup⟩
  have he (m : Label) : g • m = swap j i (swap j l m) := rfl
  refine ⟨g,by rw [he,swap_apply_of_ne_of_ne (Ne.symm hn) (Ne.symm hl.1),swap_apply_right],?_⟩
  intro m hm
  have h₁ : m ≠ j := fun h => hj (h ▸ hm)
  have h₂ : m ≠ l := fun h => hl.2.2 (h ▸ hm)
  have h₃ : m ≠ i := fun h => hi (h ▸ hm)
  rw [he,swap_apply_of_ne_of_ne h₁ h₂,swap_apply_of_ne_of_ne h₁ h₃]

theorem fixed_frame (r : Realizes k t) (ha : A.card = 4) (hi : i ∉ A) (hj : j ∉ A)
    (ha' : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    ∃ σ : M ≃ₐ[k] M, σ (fourFrame t a b c i) = fourFrame t a b c j ∧
      ∀ l ∈ A, σ (fourFrame t a b c l) = fourFrame t a b c l := by
  obtain ⟨g,hg,hf⟩ := fix_four ha hi hj
  obtain ⟨σ,hσ⟩ := r g
  have he (l) : σ (fourFrame t a b c l) = fourFrame t a b c (g • l) := by
    have hh : g • l = c ↔ l = c :=
      ⟨fun h => MulAction.injective g (h.trans (hf c hc).symm),fun h => h.symm ▸ hf c hc⟩
    simp only [fourFrame,hh,apply_ite σ,map_zero,map_inv₀,map_sub,map_ofNat,cross,
      map_div₀,map_mul,hσ,hf a ha',hf b hb,hf c hc]
  exact ⟨σ,(he i).trans (congrArg _ hg),fun l hl => (he l).trans (congrArg _ (hf l hl))⟩

end Septic
