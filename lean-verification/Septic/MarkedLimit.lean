import Septic.SixSigns

/-! Записка 46, лемма 2. Знак определяет группу простых меток.
Предельная конфигурация состоит из этой группы и копий отмеченной
метки. Нетривиальный гамильтонов предел имеет ≥ 4 разных значений. -/
namespace Septic
open Finset
variable {M : Type} [Field M] [CharZero M] {t x : Label → M} {A : Finset Label} {i : Label}

theorem Hamilton.image_bound (h : Hamilton x) (hn : ∃ j, x j ≠ 0) (B : Finset M)
    (hb : ∀ j, x j ∈ B) : 4 ≤ B.card := by
  classical
  obtain ⟨j,hj⟩ := hn
  obtain ⟨a,b,c,ha,hb',hba,hc,hca,hcb⟩ := h.four hj
  have he : ({x c,x b,x a,x j} : Finset M) ⊆ B := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> apply hb
  simpa [hc,hca,hcb,hb',hba,ha] using card_le_card he

theorem repeated_minimum (hi : i ∉ A) (ha : A.Nonempty) (ht : Function.Injective t)
    (h : Hamiltonian (repeated A t (t i))) : 3 ≤ A.card := by
  classical
  obtain ⟨_,a,b,c,d,hd,hn,hx,_⟩ := h
  let f := fractional a b c d
  let y := repeated A t (t i)
  have he : ∃ j, (f ∘ y) j ≠ 0 := by
    by_contra! hz
    obtain ⟨j,hj⟩ := ha
    have hh := fractional_difference (A := a) (B := b) (hn j) (hn i)
    have hu : f (y j) = f (y i) := (hz j).trans (hz i).symm
    rw [show fractional a b c d (repeated A t (t i) j) =
        fractional a b c d (repeated A t (t i) i) from hu,sub_self,mul_zero] at hh
    have hv := sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hd)
    simp only [repeated,if_pos hj,if_neg hi] at hv
    exact hi (ht hv ▸ hj)
  let B := A.image (f ∘ t)
  have hm (j) : (f ∘ y) j ∈ insert (f (t i)) B := by
    by_cases hj : j ∈ A
    · simp only [Function.comp_apply,y,repeated,if_pos hj]
      exact mem_insert_of_mem (mem_image_of_mem (f ∘ t) hj)
    simp [y,repeated,hj]
  have hh := hx.image_bound he _ hm
  have hu : B.card ≤ A.card := card_image_le
  have hv := card_insert_le (f (t i)) B
  omega

end Septic
