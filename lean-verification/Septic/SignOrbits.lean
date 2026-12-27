import Septic.SignTransitivity

/-! Записка 45, §6. Подсчёт разбиений. Для 3+3 учитываем
обе ориентации, поэтому одна точка даёт не более двух пар. -/
namespace Septic
open Finset

abbrev MarkedChoice := Σ _ : Label, Finset Label

def markedChoices (n : ℕ) : Finset MarkedChoice :=
  (univ : Finset Label).sigma (fun i => (univ.erase i).powersetCard n)

theorem markedChoices_card (n : ℕ) : (markedChoices n).card = 7 * Nat.choose 6 n := by
  simp [markedChoices,card_sigma,card_powersetCard,Label]

namespace SignProfile

def ordinaryTags (d : SignProfile) : Finset (Finset Label) :=
  if d.mark = none ∧ d.A.card = 3 then {d.A} else ∅

def markedTags (n : ℕ) (d : SignProfile) : Finset MarkedChoice :=
  match d.mark with
  | none => ∅
  | some i =>
    if d.A.card = n then
      if n = 3 then {⟨i,d.A⟩,⟨i,d.Aᶜ.erase i⟩} else {⟨i,d.A⟩}
    else ∅

def Carried (d e : SignProfile) (g : A7) : Prop :=
  e.mark = d.mark.map (g • ·) ∧ e.A.card = d.A.card ∧
    (shiftLabels g d.A = e.A ∨
      ∃ i, e.mark = some i ∧ d.A.card = 3 ∧ shiftLabels g d.A = e.Aᶜ.erase i)

end SignProfile

variable {ι : Type} {Z : Finset ι} {d : ι → SignProfile} {P : ι} {n : ℕ}

def SignOrbits (Z : Finset ι) (d : ι → SignProfile) : Prop :=
  ∀ P ∈ Z, ∀ g : A7, ∃ Q ∈ Z, (d P).Carried (d Q) g

theorem SignOrbits.ordinary (h : SignOrbits Z d) (hp : P ∈ Z) (hl : (d P).ordinaryLow) :
    35 ≤ (Z.biUnion (fun Q => (d Q).ordinaryTags)).card := by
  have he : (univ : Finset Label).powersetCard 3 ⊆ Z.biUnion (fun Q => (d Q).ordinaryTags) := by
    intro B hB
    obtain ⟨g,hg⟩ := move_three_labels hl.2 (mem_powersetCard.mp hB).2
    obtain ⟨Q,hQ,hq,hc,hs⟩ := h P hp g
    rw [hl.1,Option.map_none] at hq
    refine mem_biUnion.mpr ⟨Q,hQ,?_⟩
    rw [SignProfile.ordinaryTags,if_pos ⟨hq,hc.trans hl.2⟩,mem_singleton]
    rcases hs with hs|⟨i,hi,_⟩
    · exact hg.symm.trans hs
    · simp [hq] at hi
  exact le_trans (by rw [card_powersetCard]; decide) (card_le_card he)

theorem SignOrbits.marked (h : SignOrbits Z d) (hp : P ∈ Z) (hl : (d P).markedLow n) :
    7 * Nat.choose 6 n ≤ (Z.biUnion (fun Q => (d Q).markedTags n)).card := by
  rw [← markedChoices_card]
  apply card_le_card
  rintro ⟨j,B⟩ hB
  have hb : B ⊆ univ.erase j ∧ B.card = n := mem_powersetCard.mp (mem_sigma.mp hB).2
  have hj : j ∉ B := fun hj => notMem_erase j univ (hb.1 hj)
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hl.1
  obtain ⟨g,hg,he⟩ := move_marked_labels (hl.2 ▸ (d P).small) hl.2 hb.2
    ((d P).outside i hi) hj
  obtain ⟨Q,hQ,hq,hc,hs⟩ := h P hp g
  rw [hi,Option.map_some,hg] at hq
  refine mem_biUnion.mpr ⟨Q,hQ,?_⟩
  simp only [SignProfile.markedTags,hq,if_pos (hc.trans hl.2)]
  rcases hs with hs|⟨i',hi',hn,hs⟩
  · rw [← he,hs]
    split <;> simp
  · have hh : i' = j := Option.some.inj (hi'.symm.trans hq)
    subst i'
    rw [if_pos (hl.2.symm.trans hn),← he,hs]
    simp

end Septic
