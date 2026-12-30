import Septic.CurveIndexHurwitzCut

/-! Записка 04. §5. Что двойная транспозиция обязана делать с неподвижными буквами. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {a b c g : Perm Label} {i j u v : Label}

theorem Crosses.moved (h : Crosses a b) (hi : b i = i) : a i ≠ i := by
  obtain ⟨l,hl,hh⟩ := h {i} (singleton_nonempty _) (by
    intro he
    have := congrArg Finset.card he
    simp [Label] at this) (by simpa using hi)
  obtain rfl := mem_singleton.mp hl
  exact fun ha => hh (mem_singleton.mpr ha)

theorem Crosses.apart (h : Crosses a b) (ha : TwoEdges a)
    (hi : b i = i) (hj : b j = j) : a i ≠ j := by
  intro he
  have hh : a j = i := he ▸ ha.flip i
  have hn : ({i,j} : Finset Label) ≠ univ := by
    intro hu
    have ht := card_insert_le i ({j} : Finset Label)
    rw [hu,card_univ,card_singleton] at ht
    exact (by decide : ¬ Fintype.card Label ≤ 1+1) ht
  obtain ⟨l,hl,hu⟩ := h {i,j} (insert_nonempty _ _) hn (by
    simp only [mem_insert,mem_singleton]
    rintro l (rfl|rfl) <;> simp [hi,hj])
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl <;> simp [he,hh] at hu

theorem Crosses.no_single (h : Crosses a b) (ha : TwoEdges a) (hb : b.cycleType = {3}) :
    False := by
  have hc : b.support.card = 3 := by rw [← sum_cycleType,hb];rfl
  have ht : b.supportᶜ ⊆ a.support := by
    intro i hi
    exact mem_support.mpr (h.moved (notMem_support.mp (mem_compl.mp hi)))
  have he : b.supportᶜ = a.support := eq_of_subset_of_card_le ht (by
    rw [card_compl,hc,ha.1];decide)
  obtain ⟨l,hl,hu⟩ := h b.supportᶜ (card_pos.mp (by rw [he,ha.1];decide))
    (by intro hu; have := congrArg Finset.card hu; rw [he,ha.1,card_univ] at this; exact (by decide : 4 ≠ Fintype.card Label) this)
    (fun l hl => (notMem_support.mp (mem_compl.mp hl)).symm ▸ hl)
  rw [he,mem_support] at hl hu
  exact hu (a.injective.ne hl)

end Septic.CurveIndex
