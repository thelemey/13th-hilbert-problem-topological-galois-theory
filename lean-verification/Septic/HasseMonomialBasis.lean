import Septic.HasseCoordinates

/-! Записка 55. §4. Мономиальный базис поля упорядоченных корней над k(t). -/
namespace Septic.HasseWitt
open Finset Equiv IntermediateField Module Pic Frobenius
open scoped Classical IntermediateField WithZero
variable {M k : Type} [Field M] [Field k] [Algebra k M] [CharP k 17] [IsAlgClosed k]
    {z : Label → M} {t : M} (m : Cover k t z)
    (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M)) (hσ : ∀ g i, σ g (z i) = z (g i))

namespace Interpolation

include m

theorem independent : LinearIndependent k⟮t⟯ (mon z) := by
  letI := m.properties.2.1
  letI := finite_parameter m.properties.1.fg m.properties.1.trdeg m.trans
  obtain ⟨ρ,hρ⟩ := m.galois
  apply linearIndependent_of_top_le_span_of_card_eq_finrank _ (size.trans m.properties.2.2.1.symm)
  intro x _
  have he := reconstruct ρ hρ (x / delta z)
  rw [div_mul_cancel₀ _ (delta_ne_zero m.roots.inj)] at he
  rw [← he]
  apply Submodule.sum_mem
  intro u _
  obtain ⟨a,ha⟩ := coord_mem ρ z (x / delta z) u
  rw [← ha,← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self u))

noncomputable def basis (m : Cover k t z) : Basis Index k⟮t⟯ M := by
  letI := finite_parameter m.properties.1.fg m.properties.1.trdeg m.trans
  exact basisOfLinearIndependentOfCardEqFinrank (independent m) (size.trans m.properties.2.2.1.symm)

theorem basis_apply (u : Index) : basis m u = mon z u := by
  simp [basis,coe_basisOfLinearIndependentOfCardEqFinrank]

end Interpolation

end Septic.HasseWitt
