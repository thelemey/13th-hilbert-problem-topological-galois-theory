import Septic.SignTables

/-! Записка 48. Зная согласованный выбор в меньшем поле,
можно считать вариации знаков в любом общем алгебраическом
замыкании независимо от нормировки. -/
namespace Septic
open Finset
variable {k M Ω : Type} [Field k] [Field M] [Field Ω] [Algebra k M] [Algebra k Ω]
    {v : Label → M} {u : Label → Ω} {r : Ω}

def Aligned (k : Type) [Field k] [Algebra k M] (v : Label → M) :=
  ∀ g : A7, ∃ τ : M ≃ₐ[k] M, ∀ i, v (g • i) = τ (v i)

theorem Aligned.squareMotion (h : Aligned k v) : SquareMotion k v := by
  intro g
  obtain ⟨τ,ht⟩ := h g
  exact ⟨τ,fun i => by rw [ht,map_pow]⟩

theorem Aligned.other [CharZero M] (ha : Aligned k v) (h : HighSquare k v)
    (ho : crossRank k v ≠ 1) {S : Finset Label} (hc : S.card ≤ 3) (hp : S.Nonempty) :
    crossRank k (switchSigns S v) = 3 :=
  of_not_not (fun e => ho (h.coherent ha hc hp e).2)

theorem Aligned.counts [CharZero M] (ha : Aligned k v) (h : HighSquare k v) :
    SignTable k v := by
  have he := (h.cases ∅).1
  rw [switch_empty] at he
  rcases he with h1|h2|h3
  · exact Or.inr (Or.inr (h.row_three (ha.squareMotion.axes.no_short h.dimension) h1))
  · exact Or.inr (Or.inl (h.row_two h2 (fun _ => ha.other h (by rw [h2];norm_num))))
  · left
    apply h.row_one
    intro S hs
    rcases eq_empty_or_nonempty S with rfl|hp
    · rwa [switch_empty]
    · exact ha.other h (by rw [h3];norm_num) hs hp

theorem Aligned.unique [CharZero M] (ha : Aligned k v) (h : HighSquare k v)
    {S : Finset Label} (hc : S.card ≤ 3) (hr : crossRank k (switchSigns S v) = 1) :
    S = ∅ := by
  by_contra he
  have hp := nonempty_iff_ne_empty.mpr he
  obtain ⟨_,ho⟩ := h.coherent ha hc hp (by rw [hr];norm_num)
  have hb := (rank_one_log h.trdeg h.injective h.nonzero h.dimension).mp ho
  exact BothColumns.change hb (ha.squareMotion.axes.no_short h.dimension)
    h.nonzero hc hp ((h.one S).mp hr)

theorem pattern_scale (j : M →ₐ[k] Ω) (hr : r ≠ 0) (v : Label → M) (S : Finset Label) :
    crossRank k (switchSigns S (fun i => r*j (v i))) = crossRank k (switchSigns S v) := by
  have he : switchSigns S (fun i => r*j (v i)) = fun i => r*(j ∘ switchSigns S v) i := by
    funext i
    by_cases hi : i ∈ S <;> simp [switchSigns,hi]
  rw [he,crossRank_scale hr,crossRank_map]

theorem SignTable.scale (h : SignTable k v) (j : M →ₐ[k] Ω) (hr : r ≠ 0) :
    SignTable k (fun i => r*j (v i)) := by
  simpa only [SignTable,RankCounts,signCount,pattern_scale j hr] using h

theorem Aligned.recover [CharZero M] (ha : Aligned k v) (h : HighSquare k v)
    (j : M →ₐ[k] Ω) (hr : r ≠ 0) (he : ∀ i, u i^2 = (r*j (v i))^2)
    (ho : crossRank k u = 1) :
    ∃ c : Ω, c ≠ 0 ∧ ∀ i, u i = c*j (v i) := by
  obtain ⟨S,hc,hs⟩ := small_pattern (v := fun i => r*j (v i)) he
  have hh := (pattern_scale j hr v S).symm.trans ((hs.rank k).symm.trans ho)
  rw [ha.unique h hc hh,switch_empty] at hs
  rcases hs with rfl|rfl
  · exact ⟨_,hr,fun _ => rfl⟩
  · exact ⟨_,neg_ne_zero.mpr hr,fun i => (neg_mul r (j (v i))).symm⟩

end Septic
