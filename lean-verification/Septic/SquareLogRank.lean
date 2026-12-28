import Septic.CommonSign

/-! Записка 48, теорема 3. Перевод ограничений на подпространство
в точные ранги двойных отношений. -/
namespace Septic
open Module Finset
variable {k M : Type} [Field k] [Field M] [Algebra k M] {v : Label → M}

structure HighSquare (k : Type) [Field k] [Algebra k M] (v : Label → M) : Prop where
  trdeg : Algebra.trdeg k M = 3
  nonzero : ∀ i, v i ≠ 0
  distinct : Function.Injective (fun i => v i^2)
  rank : crossRank k (fun i => v i^2) = 3

namespace HighSquare
variable (h : HighSquare k v)
include h

theorem change (S : Finset Label) : HighSquare k (switchSigns S v) :=
  ⟨h.trdeg,switch_nozero S h.nonzero,switch_injective S h.distinct,
    by simpa only [switch_square] using h.rank⟩

theorem injective : Function.Injective v :=
  fun _ _ he => h.distinct (congrArg (fun y => y^2) he)

variable [CharZero M]

theorem dimension : finrank M (logSpan k v) = 4 := by
  rw [← logSpan_square k v]
  exact logSpan_four h.trdeg h.distinct (fun i => pow_ne_zero _ (h.nonzero i)) h.rank

omit h in
theorem signs_span (S : Finset Label) : logSpan k (switchSigns S v) = logSpan k v := by
  rw [← logSpan_square k (switchSigns S v),funext (switch_square S v),logSpan_square]

theorem cases (S : Finset Label) :
    (crossRank k (switchSigns S v) = 1 ∨ crossRank k (switchSigns S v) = 2 ∨
      crossRank k (switchSigns S v) = 3) ∧
    (crossRank k (switchSigns S v) ≠ 3 ↔ DropsPair (logSpan k v) (switchSigns S v)) :=
  pair_rank_cases h.trdeg (h.change S).injective (h.change S).nonzero (signs_span S) h.dimension

theorem drop (hd : crossRank k v ≠ 3) : DropsPair (logSpan k v) v := by
  simpa [switch_empty] using (h.cases ∅).2.mp (by rwa [switch_empty])

theorem one (S : Finset Label) :
    crossRank k (switchSigns S v) = 1 ↔ BothColumns (logSpan k v) (switchSigns S v) := by
  rw [rank_one_log h.trdeg (h.change S).injective (h.change S).nonzero (h.change S).dimension,
    signs_span]
  rfl

theorem from_one (hs : NoShortVector (logSpan k v)) (ho : crossRank k v = 1)
    {S : Finset Label} (hc : S.card ≤ 3) :
    crossRank k (switchSigns S v) = if S.card = 0 then 1 else if S.card = 1 then 2 else 3 := by
  have hb : BothColumns (logSpan k v) v := by
    simpa only [switch_empty] using (h.one ∅).mp (by rwa [switch_empty])
  split_ifs with he he'
  · rw [card_eq_zero.mp he,switch_empty,ho]
  · have hl := (h.cases S).1
    have hm := (h.one S).not.mpr (hb.change hs h.nonzero hc (card_pos.mp (by omega)))
    have hu := (h.cases S).2.mpr (by
      obtain ⟨i,rfl⟩ := card_eq_one.mp he'
      exact hb.single i)
    exact (hl.resolve_left hm).resolve_right hu
  · exact of_not_not (fun hn =>
      hb.many hs h.nonzero h.distinct hc (by omega) ((h.cases S).2.mp hn))

theorem coherent (ha : ∀ g : A7, ∃ τ : M ≃ₐ[k] M, ∀ i, v (g • i) = τ (v i))
    {S : Finset Label} (hc : S.card ≤ 3) (hp : S.Nonempty)
    (hd : crossRank k (switchSigns S v) ≠ 3) : S.card = 1 ∧ crossRank k v = 1 := by
  have hm (g : A7) : ∃ τ, MovesAxes (logSpan k v) g τ ∧ ∀ i, v (g • i) = τ (v i) := by
    obtain ⟨τ,hτ⟩ := ha g
    exact ⟨_,move_log τ hτ,hτ⟩
  have hs : AxisMotion (logSpan k v) := fun g => by
    obtain ⟨τ,hτ,_⟩ := hm g
    exact ⟨τ,hτ⟩
  obtain ⟨he,hb⟩ := MovesAxes.orbit (hs.no_short h.dimension) h.nonzero h.distinct hm hc hp
    ((h.cases S).2.mp hd)
  exact ⟨he,(rank_one_log h.trdeg h.injective h.nonzero h.dimension).mpr hb⟩

end HighSquare
end Septic
