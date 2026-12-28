import Septic.SquareLogRank

/-! Записка 48, §5. Канонический набор представителей с не более
чем тремя минусами. Уникальность представителя и независимость
чисел по рангам от первоначального выбора корней. -/
namespace Septic
open Finset
variable {k M : Type} [Field k] [Field M] [Algebra k M] {v u w : Label → M}
    {S T : Finset Label}

def signPatterns : Finset (Finset Label) := univ.filter (fun s => s.card ≤ 3)

theorem signPatterns_mem : S ∈ signPatterns ↔ S.card ≤ 3 := by simp [signPatterns]

theorem signPatterns_card : signPatterns.card = 64 := by
  let P := fun s : Finset Label => s.card ≤ 3
  have he := filter_card_add_filter_neg_card_eq_card (s := univ) P
  have hh : (univ.filter P).card = (univ.filter fun t => ¬ P t).card := by
    refine card_bij' (fun s _ => sᶜ) (fun t _ => tᶜ) ?_ ?_ (fun _ _ => compl_compl _)
      (fun _ _ => compl_compl _)
    · intro s hs
      simp only [P,mem_filter,mem_univ,true_and,card_compl,Fintype.card_fin] at hs ⊢
      omega
    · intro s hs
      simp only [P,mem_filter,mem_univ,true_and,card_compl,Fintype.card_fin] at hs ⊢
      omega
  rw [← hh,card_univ,Fintype.card_finset,Fintype.card_fin] at he
  change (univ.filter P).card = 64
  omega

theorem SameSignClass.trans (h : SameSignClass u v) (h' : SameSignClass v w) :
    SameSignClass u w := by
  rcases h with rfl|rfl
  · exact h'
  rcases h' with rfl|rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg _)

theorem SameSignClass.rank (k : Type) [Field k] [Algebra k M] (h : SameSignClass v w) :
    crossRank k v = crossRank k w := by
  rcases h with rfl|rfl
  · rfl
  · simpa only [neg_one_mul,Pi.neg_def] using
      (crossRank_scale (k := k) (neg_ne_zero.mpr one_ne_zero) w)

theorem signPattern_unique [CharZero M] (hn : ∀ i, v i ≠ 0)
    (hs : S.card ≤ 3) (ht : T.card ≤ 3)
    (h : SameSignClass (switchSigns S v) (switchSigns T v)) : S = T := by
  rcases h with he|he
  · ext i
    have hi := congrFun he i
    have hh := (neg_ne_self M M).mpr (hn i)
    by_cases ha : i ∈ S <;> by_cases hb : i ∈ T <;>
      simp [switchSigns,ha,hb,hh,Ne.symm hh] at hi ⊢
  · have hu := card_union_le S T
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
      (show (S ∪ T).card < (univ : Finset Label).card by rw [card_univ,Fintype.card_fin];omega)
    simp only [mem_union,not_or] at hi
    exact ((neg_ne_self M M).mpr (hn i)
      (by simpa [switchSigns,hi.1,hi.2] using (congrFun he i).symm)).elim

noncomputable def signCount (k : Type) [Field k] [Algebra k M] (v : Label → M) (r : Cardinal) : ℕ :=
  (signPatterns.filter (fun S => crossRank k (switchSigns S v) = r)).card

theorem signCount_transfer [CharZero M] (k : Type) [Field k] [Algebra k M]
    (hn : ∀ i, v i ≠ 0) (he : ∀ i, v i^2 = u i^2) (r : Cardinal) :
    signCount k v r = signCount k u r := by
  have hu (i) : u i ≠ 0 := by
    intro h
    apply pow_ne_zero 2 (hn i)
    rw [he,h];norm_num
  choose f hf hfv using fun T => small_pattern
    (u := switchSigns T v) (v := u) (fun i => (switch_square T v i).trans (he i))
  choose g hg hgu using fun T => small_pattern
    (u := switchSigns T u) (v := v) (fun i => (switch_square T u i).trans (he i).symm)
  apply card_bij' (fun S _ => f S) (fun T _ => g T)
  · intro S hs
    exact mem_filter.mpr ⟨signPatterns_mem.mpr (hf S),((hfv S).rank k).symm.trans
      (mem_filter.mp hs).2⟩
  · intro T ht
    exact mem_filter.mpr ⟨signPatterns_mem.mpr (hg T),((hgu T).rank k).symm.trans
      (mem_filter.mp ht).2⟩
  · intro S hs
    exact signPattern_unique hn (hg _) (signPatterns_mem.mp (mem_filter.mp hs).1)
      ((hgu _).symm.trans (hfv S).symm)
  · intro T ht
    exact signPattern_unique hu (hf _) (signPatterns_mem.mp (mem_filter.mp ht).1)
      ((hfv _).symm.trans (hgu T).symm)

end Septic
