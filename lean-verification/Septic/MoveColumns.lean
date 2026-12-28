import Septic.UniformChanges
import Septic.CarriedProfile

/-! Записка 48, §§5–6. Перенос линейной зависимости и образа
логарифмических скоростей полулинейными преобразованиями. -/
namespace Septic
variable {k M : Type} [Field k] [Field M] [Algebra k M]
    {W : Submodule M (Label → M)} {v u z : Label → M}
    {g : A7} {τ : M ≃+* M}

def MovesAxes (W : Submodule M (Label → M)) (g : A7) (τ : M ≃+* M) :=
  ∀ w ∈ W, ∃ y ∈ W, ∀ i, y (g • i) = τ (w i)

theorem move_log (τ : M ≃ₐ[k] M) (h : ∀ i, z (g • i) = τ (z i)) :
    MovesAxes (logSpan k z) g τ.toRingEquiv := by
  intro w hw
  obtain ⟨d,a,he⟩ := mem_logSpan.mp hw
  let D := Derivation.mk'
    (τ.toLinearMap.comp (d.toLinearMap.comp τ.symm.toLinearMap)) (by
      intro x y
      simp [Derivation.leibniz,smul_eq_mul])
  refine ⟨fun j => D (z j)/z j + τ a,mem_logSpan.mpr ⟨D,τ a,fun _ => rfl⟩,fun i => ?_⟩
  change D (z (g • i))/z (g • i) + τ a = τ (w i)
  rw [h,he,map_add,map_div₀]
  change τ (d (τ.symm (τ (z i)))) / _ + _ = _
  rw [τ.symm_apply_apply]

theorem MovesAxes.carry (h : MovesAxes W g τ) (hv : v ∈ W)
    (he : ∀ i, u (g • i) = τ (v i)) : u ∈ W := by
  obtain ⟨w,hw,hw'⟩ := h v hv
  have hh : u = w := funext fun i => by
    obtain ⟨j,rfl⟩ := (MulAction.toPerm g).surjective i
    exact (he j).trans (hw' j).symm
  exact hh.symm ▸ hw

theorem MovesAxes.drop (h : MovesAxes W g τ) (hv : DropsPair W v)
    (he : ∀ i, u (g • i) = τ (v i)) : DropsPair W u := by
  obtain ⟨a,b,hn,hm⟩ := hv
  refine ⟨τ a,τ b,by simpa using hn,h.carry hm ?_⟩
  intro i
  simp only [pairColumn,he,map_add,map_mul,map_inv₀]

theorem MovesAxes.both (h : MovesAxes W g τ) (hv : BothColumns W v)
    (he : ∀ i, u (g • i) = τ (v i)) : BothColumns W u :=
  ⟨h.carry hv.1 he,h.carry hv.2 (fun i => by simp [he])⟩

theorem move_switch {S : Finset Label} (he : ∀ i, u (g • i) = τ (v i)) (i : Label) :
    switchSigns (shiftLabels g S) u (g • i) = τ (switchSigns S v i) := by
  by_cases hi : i ∈ S <;> simp [switchSigns,shift_labels_mem,hi,he]

theorem MovesAxes.orbit [CharZero M] (hs : NoShortVector W)
    (hn : ∀ l, v l ≠ 0) (hi : Function.Injective (fun l => v l^2))
    (h : ∀ g : A7, ∃ τ, MovesAxes W g τ ∧ ∀ i, v (g • i) = τ (v i))
    {S : Finset Label} (hc : S.card ≤ 3) (hp : S.Nonempty)
    (hd : DropsPair W (switchSigns S v)) : S.card = 1 ∧ BothColumns W v := by
  have ha := Finset.card_pos.mpr hp
  obtain ⟨ha',hb⟩ := uniform_changes hs hn hi (n := S.card-1) (by omega) (by
    intro T ht
    obtain ⟨g,rfl⟩ := move_small_labels (B := T) hc (by omega)
    obtain ⟨τ,hm,he⟩ := h g
    exact hm.drop hd (move_switch he))
  exact ⟨by omega,hb⟩

end Septic
