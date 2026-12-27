import Septic.FiveRank
import Septic.MarkedReduction

/-! Записка 46, §3. Четыре простые метки и тройная пятая
противоречат независимости двух координат пятёрки. -/
namespace Septic
open Finset IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : Label → M}
    {a b c d i j : Label} {A : Finset Label}

variable [CharZero k] [CharZero M] [IsAlgClosed k]
theorem five_obstruction (r : Realizes k t) (ht : Function.Injective t)
    (hr : crossRank k t = 2) (ha : A.card = 4) (hi : i ∉ A) :
    ¬ Hamiltonian (repeated A t (t i)) := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := card_eq_four.mp ha
  have hh := (free_cross r ht).frame ht hab hac hbc
  let z := fourFrame t a b c
  let F := k⟮z d⟯
  have hc : ∀ l ∈ A, z l ∈ F := he.symm ▸ frame_constants k ht hab hac hbc
  let u (l) : F := if hl : l ∈ A then ⟨z l,hc l hl⟩ else 0
  have hu (l) (hl : l ∈ A) : (u l : M) = z l := by simp [u,hl]
  have hn : Set.InjOn u ↑A := by
    intro l hl m hm h
    apply hh.injective ht
    exact (hu l hl).symm.trans ((congrArg F.val h).trans (hu m hm))
  have hz : repeated A z (z i) = repeated A (algebraMap F M ∘ u) (z i) := by
    funext l
    by_cases hl : l ∈ A
    · simp only [repeated,if_pos hl,Function.comp_apply]
      exact (hu l hl).symm
    simp [repeated,hl]
  intro hx
  have hv : Hamiltonian (repeated A z (z i)) := hx.pullback (hh.repeated_at A i).symm
  rw [hz] at hv
  have hd := moving_algebraic (by omega) (by omega) hn hv
  rw [he] at hi
  exact (independent_pair_iff.mp (five_rank r ht hr hab hac had hbc hbd hcd hi)).2 hd

theorem RemainingGroup.five (h : RemainingGroup t i) (r : Realizes k t)
    (ht : Function.Injective t) (hr : crossRank k t = 2) :
    ∃ B : Finset Label, i ∉ B ∧ B.card = 5 ∧ Hamiltonian (repeated B t (t i)) := by
  obtain ⟨A,hi,hA,hh⟩ := h
  exact ⟨A,hi,hA.resolve_left (fun ha => five_obstruction r ht hr ha hi hh),hh⟩

end Septic
