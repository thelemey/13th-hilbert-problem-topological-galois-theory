import Septic.FourChanges

/-! Записка 48. Если оба столбца уже лежат в W, то одна
смена сохраняет зависимость, а две или три дают независимость. -/
namespace Septic
open Finset
variable {M : Type} [Field M] {W : Submodule M (Label → M)}
    {S : Finset Label} {v : Label → M} {i : Label}

theorem switch_empty (v : Label → M) : switchSigns ∅ v = v := by
  ext;simp [switchSigns]

theorem switch_insert (h : i ∉ S) (v : Label → M) :
    switchSigns {i} (switchSigns S v) = switchSigns (insert i S) v := by
  funext l
  by_cases hl : l = i
  · subst l;simp [switchSigns,h]
  · simp [switchSigns,hl]

theorem switch_square (S : Finset Label) (v : Label → M) (i) :
    switchSigns S v i ^ 2 = v i ^ 2 := by
  by_cases h : i ∈ S <;> simp [switchSigns,h]

theorem switch_nozero (S : Finset Label) (hn : ∀ i, v i ≠ 0) (i) :
    switchSigns S v i ≠ 0 := by
  by_cases h : i ∈ S <;> simp [switchSigns,h,hn]

theorem switch_injective (S : Finset Label) (hi : Function.Injective (fun l => v l^2)) :
    Function.Injective (fun l => switchSigns S v l^2) := by
  simpa only [switch_square] using hi

theorem BothColumns.pair (h : BothColumns W v) (a b : M) : pairColumn v a b ∈ W :=
  W.add_mem (W.smul_mem a h.1) (W.smul_mem b h.2)

theorem BothColumns.single (h : BothColumns W v) (i : Label) :
    DropsPair W (switchSigns {i} v) := by
  refine ⟨1,-v i^2,Or.inl one_ne_zero,?_⟩
  have he : switchSigns {i} (pairColumn v 1 (-v i^2)) = pairColumn v 1 (-v i^2) := by
    funext l
    by_cases hl : l = i
    · subst l
      by_cases hi : v i = 0
      · simp [switchSigns,pairColumn,hi]
      · simp [switchSigns,pairColumn];field_simp
    · simp [switchSigns,hl]
  rw [pair_switch,he]
  exact h.pair _ _

variable [CharZero M]

theorem NoShortVector.vanish (h : NoShortVector W) (hs : S.card ≤ 3)
    (hw : v ∈ W) (hu : switchSigns S v ∈ W) (hi : i ∈ S) : v i = 0 := by
  have he := h S hs _ (W.sub_mem hw hu) (by intro j hj;simp [switchSigns,hj])
  have hh := congrFun he i
  simp only [Pi.sub_apply,switchSigns,if_pos hi,Pi.zero_apply,sub_neg_eq_add,← two_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left two_ne_zero

theorem BothColumns.change (h : BothColumns W v) (hw : NoShortVector W)
    (hn : ∀ l, v l ≠ 0) (hs : S.card ≤ 3) (hp : S.Nonempty) :
    ¬ BothColumns W (switchSigns S v) := by
  obtain ⟨i,hi⟩ := hp
  exact fun he => hn i (hw.vanish hs h.1 he.1 hi)

theorem BothColumns.many (h : BothColumns W v) (hw : NoShortVector W)
    (hn : ∀ l, v l ≠ 0) (hi : Function.Injective (fun l => v l^2))
    (hs : S.card ≤ 3) (hp : 1 < S.card) : ¬ DropsPair W (switchSigns S v) := by
  rintro ⟨a,b,hab,hm⟩
  rw [pair_switch] at hm
  have he l hl := pair_zero (hn l) (hw.vanish hs (h.pair a b) hm hl)
  have ha : a ≠ 0 := by
    obtain ⟨l,hl⟩ := card_pos.mp (by omega : 0 < S.card)
    exact fun e => (hab.resolve_left (not_not.mpr e)) (by simp [he l hl,e])
  obtain ⟨i,h₁,j,h₂,hij⟩ := one_lt_card.mp hp
  exact hij (hi (mul_left_cancel₀ (neg_ne_zero.mpr ha) ((he i h₁).symm.trans (he j h₂))))

end Septic
