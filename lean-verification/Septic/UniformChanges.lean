import Septic.ColumnChanges

/-! Записка 48. Если зависимость имеет место на всём слое
по числу минусов от одного до трёх, то это первый слой,
а у исходной семёрки оба столбца лежат в W. -/
namespace Septic
open Finset
variable {M : Type} [Field M] [CharZero M] {W : Submodule M (Label → M)}
    {S : Finset Label} {v : Label → M} {n : ℕ}

omit [CharZero M] in
theorem BothColumns.drop (h : BothColumns W v) : DropsPair W v :=
  ⟨1,0,Or.inl one_ne_zero,h.pair _ _⟩

theorem lower_changes (h : NoShortVector W) (hn : ∀ l, v l ≠ 0)
    (hi : Function.Injective (fun l => v l^2)) (hs : S.card ≤ 3)
    (hd : ∀ T : Finset Label, T.card = S.card+1 → DropsPair W (switchSigns T v)) :
    BothColumns W (switchSigns S v) := by
  have hc : 4 ≤ Sᶜ.card := by rw [card_compl,Fintype.card_fin];omega
  refine four_changes h hc (switch_nozero S hn) (switch_injective S hi) ?_
  intro i hl
  have hm := mem_compl.mp hl
  rw [switch_insert hm]
  exact hd _ (card_insert_of_notMem hm)

theorem uniform_changes (h : NoShortVector W) (hn : ∀ l, v l ≠ 0)
    (hi : Function.Injective (fun l => v l^2)) (hc : n ≤ 3)
    (hd : ∀ T : Finset Label, T.card = n+1 → DropsPair W (switchSigns T v)) :
    n = 0 ∧ BothColumns W v := by
  induction n with
  | zero =>
    have hh := lower_changes h hn hi (S := ∅) (by simp) hd
    exact ⟨rfl,by rwa [switch_empty] at hh⟩
  | succ n ih =>
    have hl (T : Finset Label) (ht : T.card = n+1) : BothColumns W (switchSigns T v) :=
      lower_changes h hn hi (by omega) (fun U hu => hd _ (by omega))
    obtain ⟨rfl,hh⟩ := ih (by omega) (fun T ht => (hl T ht).drop)
    exact (hh.change h hn (S := {0}) (by simp) (by simp) (hl _ (by simp))).elim

end Septic
