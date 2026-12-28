import Septic.MoveColumns

/-! Записка 48, §§5–6. При наличии выбора пониженного ранга
любая чистая перемена знаков общая. Достаточно одной орбиты
чистых перемен и леммы о четырёх соседях. -/
namespace Septic
open Finset
variable {M : Type} [Field M] {W : Submodule M (Label → M)}
    {u v : Label → M} {S : Finset Label}

def SameSignClass (u v : Label → M) := u = v ∨ u = -v

theorem SameSignClass.symm (h : SameSignClass u v) : SameSignClass v u := by
  rcases h with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg _).symm

theorem SameSignClass.drop (h : SameSignClass u v) (hd : DropsPair W u) :
    DropsPair W v := by
  rcases h with rfl|rfl
  · exact hd
  obtain ⟨a,b,hn,hm⟩ := hd
  have he : pairColumn (-v) a b = -pairColumn v a b := by
    ext i;simp [pairColumn];ring
  rw [he] at hm
  exact ⟨a,b,hn,(W.neg_mem_iff).mp hm⟩

theorem SameSignClass.both (h : SameSignClass u v) (hb : BothColumns W u) :
    BothColumns W v := by
  rcases h with rfl|rfl
  · exact hb
  have he : (fun l => ((-v) l)⁻¹) = -(fun l => (v l)⁻¹) := by ext;simp
  exact ⟨(W.neg_mem_iff).mp hb.1,(W.neg_mem_iff).mp (he ▸ hb.2)⟩

theorem small_pattern (he : ∀ i, u i^2 = v i^2) :
    ∃ S : Finset Label, S.card ≤ 3 ∧ SameSignClass u (switchSigns S v) := by
  classical
  let S := univ.filter (fun i => u i = -v i)
  have hw : u = switchSigns S v := by
    funext i
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (he i) with h|h
    · simp [switchSigns,S,h]
    · simp [switchSigns,S,h]
  by_cases hs : S.card ≤ 3
  · exact ⟨S,hs,Or.inl hw⟩
  refine ⟨Sᶜ,by rw [card_compl,Fintype.card_fin];omega,Or.inr (hw.trans ?_)⟩
  ext i
  by_cases hi : i ∈ S <;> simp [switchSigns,hi]

theorem pure_orbit [CharZero M] (hs : NoShortVector W) (hn : ∀ l, v l ≠ 0)
    (hi : Function.Injective (fun l => v l^2)) (hd : DropsPair W v)
    (hc : S.card ≤ 3)
    (hm : ∀ g : A7, ∃ τ : M ≃+* M, MovesAxes W 1 τ ∧
      SameSignClass (τ ∘ v) (switchSigns (shiftLabels g S) v)) :
    S = ∅ := by
  by_contra hh
  have hp := nonempty_iff_ne_empty.mpr hh
  have he (T : Finset Label) (ht : T.card = S.card) :
      DropsPair W (switchSigns T v) ∧ (BothColumns W v → BothColumns W (switchSigns T v)) := by
    obtain ⟨g,rfl⟩ := move_small_labels hc ht
    obtain ⟨τ,ha,hb⟩ := hm g
    have hr (i) : (τ ∘ v) ((1 : A7) • i) = τ (v i) := by simp
    exact ⟨hb.drop (ha.drop hd hr),fun h => hb.both (ha.both h hr)⟩
  have hn' := card_pos.mpr hp
  have hb := (uniform_changes hs hn hi (n := S.card-1) (by omega)
    (fun T ht => (he T (by omega)).1)).2
  exact hb.change hs hn hc hp ((he S rfl).2 hb)

end Septic
