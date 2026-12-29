import Septic.DiagramPencil

/-! Записка 50. Лемма 2. Разбиение шести точек на две неколлинеарные тройки в абстрактной геометрии инцидентности. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {α : Type}

structure Incidence (S : Finset α) (L : Set (Finset α)) : Prop where
  bound : ∀ l ∈ L, l.card ≤ 4
  through : ∀ t ⊆ S, t.card = 2 → ∃ l ∈ L, t ⊆ l
  unique : ∀ t : Finset α, t.card = 2 → ∀ l ∈ L, ∀ m ∈ L, t ⊆ l → t ⊆ m → l = m

def Triangle (L : Set (Finset α)) (t : Finset α) : Prop :=
  t.card = 3 ∧ ∀ l ∈ L, ¬ t ⊆ l

variable [DecidableEq α] {S : Finset α} {L : Set (Finset α)}

theorem Incidence.triangle (h : Incidence S L) {l t : Finset α} (hl : l ∈ L)
    (ht : t.card = 2) (hs : t ⊆ l) {x : α} (hx : x ∉ l) :
    Triangle L (insert x t) := by
  refine ⟨by rw [card_insert_of_notMem (mt (@hs x) hx),ht],?_⟩
  intro m hm he
  have hh := h.unique t ht l hl m hm hs (Subset.trans (subset_insert _ _) he)
  exact hx (hh.symm ▸ he (mem_insert_self _ _))

theorem Incidence.partition (h : Incidence S L) (hS : S.card = 6) :
    ∃ t u, Triangle L t ∧ Triangle L u ∧ t ∪ u = S := by
  obtain ⟨a,ha,ha'⟩ := exists_subset_card_eq (show 2 ≤ S.card by omega)
  obtain ⟨l,hl,hal⟩ := h.through a ha ha'
  have hn : ¬ S ⊆ l := fun he => by have := (card_le_card he).trans (h.bound l hl); omega
  obtain ⟨x,hx,hxl⟩ := not_subset.mp hn
  let t := insert x a
  have ht : Triangle L t := h.triangle hl ha' hal hxl
  have hs : t ⊆ S := insert_subset hx ha
  let u := S \ t
  have hu : u.card = 3 := by rw [show u = S \ t from rfl,card_sdiff_of_subset hs,hS,ht.1]
  have he : t ∪ u = S := union_sdiff_of_subset hs
  by_cases hh : ∀ m ∈ L, ¬ u ⊆ m
  · exact ⟨t,u,ht,⟨hu,hh⟩,he⟩
  push Not at hh
  obtain ⟨m,hm,hum⟩ := hh
  obtain ⟨y,hy,hym⟩ := not_subset.mp (ht.2 m hm)
  let r := t.erase y
  have hr : r.card = 2 := by rw [show r = t.erase y from rfl,card_erase_of_mem hy,ht.1]
  obtain ⟨n,hn,hrn⟩ := h.through r ((erase_subset _ _).trans hs) hr
  have hun : ¬ u ⊆ n := by
    intro hn'
    have hsub : r ∪ u ⊆ n := union_subset hrn hn'
    have hd : Disjoint r u := disjoint_left.mpr fun _ h₁ h₂ =>
      (mem_sdiff.mp h₂).2 (mem_of_mem_erase h₁)
    have hle := (card_le_card hsub).trans (h.bound n hn)
    rw [card_union_of_disjoint hd,hr,hu] at hle
    omega
  obtain ⟨z,hz,hzn⟩ := not_subset.mp hun
  have hz' : (u.erase z).card = 2 := by rw [card_erase_of_mem hz,hu]
  refine ⟨_,_,h.triangle hn hr hrn hzn,h.triangle hm hz' ((erase_subset _ _).trans hum) hym,?_⟩
  rw [← he]
  change insert z (t.erase y) ∪ insert y (u.erase z) = t ∪ u
  ext i
  simp only [mem_union,mem_insert,mem_erase]
  by_cases hi : i = y <;> by_cases hj : i = z <;> subst_vars <;> tauto

end Septic.Descent
