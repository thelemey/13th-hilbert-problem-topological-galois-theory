import Septic.VeroneseVolumes
import Septic.MatchUnique

/-! Записка 50. Лемма 2. Совпадение на шести метках восстанавливает одну замену для всей шестёрки. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
open Quarter

def Related (t u : Label → M) (s : Finset Label) :=
  ∃ (X Y : Form M) (d : Label → M), determinant X ≠ 0 ∧ determinant Y ≠ 0 ∧
    ∀ i ∈ s, d i ≠ 0 ∧ ∀ j, quad (X j) (t i) = d i * quad (Y j) (u i)

theorem Related.project (ht : Function.Injective t) (hu : Function.Injective u)
    (hs : 5 ≤ s.card) (h : Related t u s) (r : Label) (hr : r ∈ s) :
    ∃ f : Frame M, s.erase r ⊆ matched f t u := by
  obtain ⟨X,Y,d,_,hy,he⟩ := h
  let w (i) := d i * (u r-u i)/(t r-t i)
  have hn (i) (hi : i ∈ s.erase r) : t r-t i ≠ 0 :=
    sub_ne_zero.mpr (ht.ne (mem_erase.mp hi).1.symm)
  have hw (i) (hi : i ∈ s.erase r) : w i ≠ 0 :=
    div_ne_zero (mul_ne_zero (he i (mem_of_mem_erase hi)).1
      (sub_ne_zero.mpr (hu.ne (mem_erase.mp hi).1.symm))) (hn i hi)
  apply weighted_graph ht hu (by rw [card_erase_of_mem hr];omega) hw
    (k := determinant X / (d r * determinant Y))
  intro i hi j hj
  have hh := volume_scale (he i (mem_of_mem_erase hi)).2
    (he j (mem_of_mem_erase hj)).2 (he r hr).2
  rw [volume_eq,volume_eq] at hh
  unfold w
  have hr' := (he r hr).1
  have hi' := hn i hi
  have hj' := hn j hj
  field_simp
  linear_combination hh

theorem Related.graph (ht : Function.Injective t) (hu : Function.Injective u)
    (hs : 5 ≤ s.card) (h : Related t u s) :
    ∃ f : Frame M, s ⊆ matched f t u := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < s.card by omega)
  obtain ⟨f,hf⟩ := h.project ht hu hs i hi
  obtain ⟨g,hg⟩ := h.project ht hu hs j hj
  have hj' := mem_erase.mpr ⟨hij.symm,hj⟩
  have hc : 3 ≤ ((s.erase i).erase j).card := by
    rw [card_erase_of_mem hj',card_erase_of_mem hi]
    omega
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq hc
  have h₁ : T ⊆ matched f t u := hT.trans ((erase_subset _ _).trans hf)
  have h₂ : T ⊆ matched g t u := by
    intro k hk
    obtain ⟨hn,hs⟩ := mem_erase.mp (hT hk)
    exact hg (mem_erase.mpr ⟨hn,mem_of_mem_erase hs⟩)
  have he := match_unique ht hc h₁ h₂
  refine ⟨f,?_⟩
  intro k hk
  by_cases hn : k = i
  · rw [he,hn]
    exact hg (mem_erase.mpr ⟨hij,hi⟩)
  exact hf (mem_erase.mpr ⟨hn,hk⟩)

theorem NoSix.excludes (h : NoSix t u) (ht : Function.Injective t) (hu : Function.Injective u)
    (hs : 6 ≤ s.card) : ¬ Related t u s := by
  intro he
  obtain ⟨f,hf⟩ := he.graph ht hu (by omega)
  have := (card_le_card hf).trans (h f)
  omega

end Septic.Descent
