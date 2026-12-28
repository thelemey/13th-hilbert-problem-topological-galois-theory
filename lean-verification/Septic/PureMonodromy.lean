import Septic.PureMove

/-! Записка 48, §5. Сопряжение чистой перемены любым
подъёмом перестановки меток. Знаки самого подъёма сокращаются. -/
namespace Septic
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {v : Label → Ω} {S : Finset Label} {g : A7}

def SquareMotion (k : Type) [Field k] [Algebra k Ω] (v : Label → Ω) :=
  ∀ g : A7, ∃ α : Ω ≃ₐ[k] Ω, ∀ i, v (g • i)^2 = α (v i^2)

theorem conjugated_signs (α σ : Ω ≃ₐ[k] Ω)
    (hα : ∀ i, v (g • i)^2 = α (v i^2))
    (hσ : SameSignClass (σ ∘ v) (switchSigns S v)) :
    SameSignClass ((α * σ * α⁻¹) ∘ v) (switchSigns (shiftLabels g S) v) := by
  have he (i : Label) : (α.symm (v (g • i)))^2 = v i ^ 2 := by
    rw [← map_pow,hα,α.symm_apply_apply]
  have hh (i : Label) : switchSigns (shiftLabels g S) v (g • i) =
      if i ∈ S then -v (g • i) else v (g • i) := by
    simp only [switchSigns,shift_labels_mem]
  rcases hσ with h|h
  · left
    funext j
    obtain ⟨i,hj⟩ := (MulAction.toPerm g).surjective j
    change g • i = j at hj
    subst j
    have hu : σ (v i) = switchSigns S v i := congrFun h i
    change α (σ (α.symm (v (g • i)))) = _
    rw [hh]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (he i) with hf|hf <;>
      have hw := congrArg α hf <;> rw [α.apply_symm_apply] at hw <;>
      rw [hf] <;> by_cases hi : i ∈ S <;> simp [hu,switchSigns,hi,hw]
  · right
    funext j
    obtain ⟨i,hj⟩ := (MulAction.toPerm g).surjective j
    change g • i = j at hj
    subst j
    have hu : σ (v i) = -switchSigns S v i := congrFun h i
    change α (σ (α.symm (v (g • i)))) = -switchSigns (shiftLabels g S) v (g • i)
    rw [hh]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (he i) with hf|hf <;>
      have hw := congrArg α hf <;> rw [α.apply_symm_apply] at hw <;>
      rw [hf] <;> by_cases hi : i ∈ S <;> simp [hu,switchSigns,hi,hw]

theorem SameSignClass.squares {w : Label → Ω}
    (h : SameSignClass w (switchSigns S v)) (i) : w i^2 = v i^2 := by
  rcases h with rfl|rfl <;> simp [switch_square]

variable [CharZero Ω]

theorem SquareMotion.axes (h : SquareMotion k v) : AxisMotion (logSpan k v) := by
  intro g
  obtain ⟨α,ha⟩ := h g
  rw [← logSpan_square k v]
  exact ⟨_,move_log α (z := fun i => v i^2) ha⟩

theorem SquareMotion.common (h : SquareMotion k v)
    (hw : Module.finrank Ω (logSpan k v) = 4)
    (hn : ∀ i, v i ≠ 0) (hi : Function.Injective (fun i => v i^2))
    (hd : DropsPair (logSpan k v) v) (σ : Ω ≃ₐ[k] Ω)
    (hs : ∀ i, (σ (v i))^2 = v i^2) : SameSignClass (σ ∘ v) v := by
  obtain ⟨S,hc,he⟩ := small_pattern (u := σ ∘ v) hs
  have hz : S = ∅ := by
    refine pure_orbit (h.axes.no_short hw) hn hi hd hc (fun g => ?_)
    obtain ⟨α,ha⟩ := h g
    let τ := α * σ * α⁻¹
    have ht := conjugated_signs (g := g) α σ ha he
    refine ⟨τ.toRingEquiv,?_,ht⟩
    rw [← logSpan_square k v]
    apply move_log τ
    intro i
    rw [one_smul,map_pow]
    exact (ht.squares i).symm
  rwa [hz,switch_empty] at he

end Septic
