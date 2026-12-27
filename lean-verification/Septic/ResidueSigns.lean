import Septic.MovingPlace
import Septic.MovingFraction

/-! Записка 44, §5. При сближении значений ветвления каждый корень
имеет вычет ±1. Выбираем знак в каждом из двух блоков. -/
namespace Septic
open IsLocalRing
variable {M : Type} [Field M] {V : ValuationSubring M}

theorem Reduces.neg {x : M} {u : Resid V} (h : Reduces V x u) :
    Reduces V (-x) (-u) := by
  simpa only [zero_sub] using (Reduces.zero V).sub h

theorem positive_lift {y : M} (h : Reduces V (y^2) 1) :
    ∃ z : M, z^2 = y^2 ∧ Reduces V z 1 := by
  have hn : y ≠ 0 := by
    intro he
    exact h.ne_zero one_ne_zero (by simp [he])
  have hm : y ∈ V := by
    rcases V.mem_or_inv_mem y with hy|hy
    · exact hy
    obtain ⟨a,ha,_⟩ := h
    have hh : y^2 ∈ V := ha ▸ a.property
    simpa [pow_two,mul_assoc,hn] using V.toSubring.mul_mem hh hy
  let r := residue V (⟨y,hm⟩ : V)
  have hr : Reduces V y r := ⟨⟨y,hm⟩,rfl,rfl⟩
  have he : r^2 = 1^2 := ((hr.pow 2).unique h).trans (one_pow _).symm
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with hz|hz
  · exact ⟨y,rfl,hz ▸ hr⟩
  · exact ⟨-y,neg_sq y,by simpa only [hz,neg_neg] using hr.neg⟩

theorem residue_signs {p q : M} {t y : Label → M} {u : Label → Resid V} {v : Resid V}
    (ht : ∀ i, Reduces V (t i) (u i)) (hp : Reduces V p v) (hq : Reduces V q v)
    (hu : MovingLimit u v) (hy : ∀ i, y i^2 = moving p q (t i)) (s : Finset Label) :
    ∃ z : Label → M, (∀ i, z i^2 = y i^2) ∧
      ∀ i, Reduces V (z i) (if i ∈ s then 1 else -1) := by
  have hh (i) : Reduces V (y i^2) 1 := by
    have hn := sub_ne_zero.mpr (hu.2.1 i)
    rw [hy,moving]
    simpa only [div_self hn] using ((ht i).sub hp).div ((ht i).sub hq) hn
  choose w hw hw' using fun i => positive_lift (hh i)
  refine ⟨fun i => if i ∈ s then w i else -w i,fun i => ?_,fun i => ?_⟩
  · dsimp only
    split_ifs <;> simp [hw]
  · dsimp only
    split_ifs
    · exact hw' i
    · exact (hw' i).neg

end Septic
