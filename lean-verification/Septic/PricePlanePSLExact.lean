import Septic.PricePlanePSLHom
import Septic.PricePlaneBounds

/-! Записка 58. §§3–4. Изоморфизм GL₃(𝔽₂) с PSL₂(𝔽₇) и точный минимум для последней. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField Equiv
namespace Plane
variable {k M P G : Type} [Field k] [Field M] [Field P] [Algebra k M] [Algebra k P]
    [IsAlgClosed k] [CharZero k] [CharZero M] [IsAlgClosed M] [Group G] [Finite G]
    {ρ : G →* (P ≃ₐ[k] P)} {n : ℕ} {x : Fin n → P}

open Projective

theorem projective_iso : Nonempty (Binary.J ≃* Q) := by
  letI : IsSimpleGroup Binary.J := fano_simple
  obtain ⟨f,hf⟩ := Projective.hom
  have hi : Function.Injective f := by
    rcases f.normal_ker.eq_bot_or_eq_top with h|h
    · exact (MonoidHom.ker_eq_bot_iff f).mp h
    exact (hf (MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top _))).elim
  have he := index_from_order hi
  have hl := Nat.card_le_card_of_injective f hi
  rw [Binary.size] at he hl
  have := psl_bound
  have hc : Nat.card Binary.J = Nat.card Q := by rw [Binary.size];omega
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩)⟩

theorem psl_exact {σ : Q →* (P ≃ₐ[k] P)}
    (j : P →ₐ[k] M) (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective σ) (hl : LinearAction σ x) :
    price σ j 1 = 4 := by
  obtain ⟨e⟩ := projective_iso
  have hc : Nat.card Q = 168 := (Nat.card_congr e.toEquiv).symm.trans Binary.size
  obtain ⟨g,hg,_⟩ := Binary.embedding
  have hm : Function.Injective (g.comp e.symm.toMonoidHom) := hg.comp e.symm.injective
  apply le_antisymm _ (plane_lower hm hc j hi ht hu hl)
  have he : Function.Injective e.toMonoidHom := e.injective
  have hp := quartic_upper j hu he
  have hh := index_from_order he
  rw [Binary.size,hc] at hh
  omega

end Plane

end Septic.Price
