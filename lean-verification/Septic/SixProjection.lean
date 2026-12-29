import Septic.MatchUnique
import Septic.SixTriangles

/-! Записка 50. Лемма 2. Две тройки задают графики, проходящие через остальные шесть пар и избегающие выделенной пары. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
open Quarter

def lines (t u : Label → M) (i : Label) : Set (Finset Label) :=
  {l | ∃ f : Frame M, i ∈ matched f t u ∧ l = (matched f t u).erase i}

theorem projected (ht : Function.Injective t) (hu : Function.Injective u)
    (h : NoSix t u) (i : Label) : Incidence (univ.erase i) (lines t u i) := by
  have ht' (s : Finset Label) (hs : s ⊆ univ.erase i) (hn : s.card = 2) :
      (insert i s).card = 3 := by
    rw [card_insert_of_notMem (subset_erase.mp hs).2,hn]
  constructor
  · rintro l ⟨f,hf,rfl⟩
    rw [card_erase_of_mem hf]
    have := h f
    omega
  · intro s hs hn
    obtain ⟨f,hf⟩ := match_three ht hu (ht' s hs hn)
    exact ⟨_,⟨f,hf (mem_insert_self _ _),rfl⟩,subset_erase.mpr
      ⟨(subset_insert _ _).trans hf,(subset_erase.mp hs).2⟩⟩
  rintro s hs l ⟨f,hf,rfl⟩ m ⟨g,hg,rfl⟩ hl hm
  have hn := (subset_erase.mp hl).2
  have he := match_unique ht (ht' s (subset_erase.mpr ⟨subset_univ _,hn⟩) hs)
    (insert_subset hf (subset_erase.mp hl).1) (insert_subset hg (subset_erase.mp hm).1)
  rw [he]

theorem avoid_label (ht : Function.Injective t) (hu : Function.Injective u)
    (h : NoSix t u) (i : Label) :
    ∃ f g : Frame M, i ∉ matched f t u ∧ i ∉ matched g t u ∧
      ∀ j, j ≠ i → j ∈ matched f t u ∨ j ∈ matched g t u := by
  obtain ⟨s,r,hs,hr,he⟩ := (projected ht hu h i).partition
    (by rw [card_erase_of_mem (mem_univ i),card_univ];decide)
  have pick (T : Finset Label) (hT : Triangle (lines t u i) T) (hle : T ⊆ univ.erase i) :
      ∃ f, i ∉ matched f t u ∧ T ⊆ matched f t u := by
    obtain ⟨f,hf⟩ := match_three ht hu hT.1
    exact ⟨f,fun hi => hT.2 _ ⟨f,hi,rfl⟩ (subset_erase.mpr ⟨hf,(subset_erase.mp hle).2⟩),hf⟩
  obtain ⟨f,hf,hfs⟩ := pick s hs (by rw [← he]; exact subset_union_left)
  obtain ⟨g,hg,hgr⟩ := pick r hr (by rw [← he]; exact subset_union_right)
  refine ⟨f,g,hf,hg,?_⟩
  intro j hj
  have hj' : j ∈ univ.erase i := mem_erase.mpr ⟨hj,mem_univ _⟩
  rw [← he] at hj'
  exact (mem_union.mp hj').imp (fun h => hfs h) (fun h => hgr h)

end Septic.Descent
