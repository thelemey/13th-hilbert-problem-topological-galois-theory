import Septic.HasseBranchPair
import Septic.HasseBranchResidues
import Septic.HasseBranchLocalBasis

/-! Записка 55. §4. Семь формальных корней над t = a + z² во всех 42 точках ветвления. -/
namespace Septic.HasseWitt
open Finset Frobenius
open Polynomial hiding constantCoeff
open scoped Classical PowerSeries
variable {k : Type} [Field k] {a b : k}

namespace Branch
open PowerSeries (constantCoeff rescale)
local notation "Z" => PowerSeries.X
local notation "η" => PowerSeries.C
variable {Q : k[X]}
set_option maxHeartbeats 600000

open Equiv
variable [CharP k 17] [IsAlgClosed k]

theorem series_roots (ha : (disc (X:k[X])).IsRoot a) :
    ∃ x : Label → k⟦X⟧, Simple x ∧ ∀ i, Solves a (x i) := by
  obtain ⟨u,he,hu⟩ := residues ha
  have hn : (1:Label) ≠ 2 := by decide
  obtain ⟨ht,hs⟩ := isolated he hn hu
  obtain ⟨y,hy,hc,hd⟩ := conjugate_pair (critical (repeat_of_eq he hn hu)).2.1 ht
  have pick (i : Label) : ∃ v, Solves a v ∧ constantCoeff v = u i ∧
      (i = 1 → v = y) ∧ (i = 2 → v = rescale (-1:k) y) ∧
      (i ≠ 1 → i ≠ 2 → rescale (-1:k) v = v) := by
    by_cases h : i = 1
    · subst i
      exact ⟨y,hy,hc,fun _ => rfl,fun e => (hn e).elim,fun e => (e rfl).elim⟩
    by_cases g : i = 2
    · subst i
      exact ⟨_,hy.conjugate,(rescale_constant y).trans (hc.trans hu),fun e => (h e).elim,
        fun _ => rfl,fun _ e => (e rfl).elim⟩
    obtain ⟨hr,hr'⟩ := ordinary_label he hu i h g
    obtain ⟨v,hv,hv',hv''⟩ := leaf hr hr'
    exact ⟨v,hv,hv',fun e => (h e).elim,fun e => (g e).elim,fun _ _ => hv''⟩
  choose x hx using pick
  have h1 := (hx 1).2.2.1 rfl
  have h2 := (hx 2).2.2.2.1 rfl
  refine ⟨x,⟨?_,?_,?_⟩,fun i => (hx i).1⟩
  · intro i
    by_cases h : i = 1
    · subst i;rw [swap_apply_left,h1,h2]
    by_cases g : i = 2
    · subst i;rw [swap_apply_right,h1,h2,twice]
    rw [swap_apply_of_ne_of_ne h g]
    exact (hx i).2.2.2.2 h g
  · rw [h1,h2]
    exact hd
  intro i j hij h
  rw [(hx j).2.1,(hx i).2.1]
  by_cases hj : j = 1 ∨ j = 2
  · have aux : ∀ i j : Label, i < j → (i ≠ 1 ∨ j ≠ 2) → (j = 1 ∨ j = 2) → i ≠ 1 ∧ i ≠ 2 :=
      by decide
    obtain ⟨hl,hr⟩ := aux i j hij h hj
    exact (hs i hl hr j hij.ne').symm
  exact hs j (fun e => hj (.inl e)) (fun e => hj (.inr e)) i hij.ne

theorem formal_local_basis (ha : (disc (X:k[X])).IsRoot a) :
    ∃ x : Label → k⟦X⟧, (∀ i, Solves a (x i)) ∧ Simple x ∧
      ∀ (r : ℕ) (y : Ext k⟦X⟧ (Fin 6) r),
        deckExt (0:Fin 6) k r y = y ↔ ∃! c, combination x c = y := by
  obtain ⟨x,hx,hp⟩ := series_roots ha
  exact ⟨x,hp,hx,fun _ y => hx.local_basis y⟩


end Branch

end Septic.HasseWitt
