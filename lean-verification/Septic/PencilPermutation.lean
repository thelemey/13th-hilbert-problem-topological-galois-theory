import Septic.DiagramParameters

/-! Записка 47. Сопряжение свободного пучка переставляет
ветви и тем самым действует на неупорядоченных парах. -/
namespace Septic.Diagram
variable {M : Type} [Field M] {x T : Label → M} {U W : Form M} {z : Row M}

theorem RegularPencil.fixed (h : RegularPencil x T U W z) (σ : M ≃+* M)
    (hx : ∀ i, σ (x i) = x i) (ht : ∀ i, σ (T i) = T i) :
    mapForm σ.toRingHom U = U ∧ mapForm σ.toRingHom W = W := by
  have he : σ.toRingHom ∘ x = x := funext hx
  have hf : σ.toRingHom ∘ T = T := funext ht
  have hl := h.left.map σ.toRingHom
  have hr := h.right.map σ.toRingHom
  rw [he,hf,map_one,map_zero] at hl hr
  have hu := isUnit_iff_ne_zero.mpr h.rank
  exact ⟨hl.unique h.left hu,hr.unique h.right hu⟩

theorem member_map (σ : M →+* M) (U W : Form M) (u : M) :
    mapForm σ (member U W u) = member (mapForm σ U) (mapForm σ W) (σ u) := by
  funext i l
  simp [mapForm,member]

theorem RegularPencil.permutation (h : RegularPencil x T U W z) (σ : M ≃+* M)
    (hl : mapForm σ.toRingHom U = U) (hr : mapForm σ.toRingHom W = W) :
    ∃ e : Equiv.Perm (Fin 3), ∀ i, σ (z i) = z (e i) := by
  have hs (i) : ∃ l, z l = σ (z i) := by
    apply (h.branches _).mp
    have hh := determinant_map σ.toRingHom (member U W (z i))
    rw [member_map,hl,hr,(h.diagram i).rank,map_zero] at hh
    exact hh
  choose e he using hs
  have hi : Function.Injective e := by
    intro i l hil
    apply h.distinct
    apply σ.injective
    rw [← he,← he,hil]
  exact ⟨Equiv.ofBijective e ⟨hi,Finite.surjective_of_injective hi⟩,fun i => (he i).symm⟩

theorem complement : ∀ i l : Fin 3, i ≠ l → ∃ n : Fin 3, n ≠ i ∧ n ≠ l := by decide

theorem other_two : ∀ a b c i l : Fin 3, a ≠ b → a ≠ c → b ≠ c → a ≠ i → a ≠ l → i ≠ l →
    b = i ∧ c = l ∨ b = l ∧ c = i := by decide

end Septic.Diagram
