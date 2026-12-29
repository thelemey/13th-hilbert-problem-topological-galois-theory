import Septic.HasseDifferentialIndependence

/-! Записка 55. §4. Голоморфные формы порождаются допустимыми мономами с множителем dt/Δ. -/
namespace Septic.HasseWitt
open Finset Equiv IntermediateField Module Pic Frobenius
open scoped Classical IntermediateField WithZero
variable {M k : Type} [Field M] [Field k] [Algebra k M] [CharP k 17] [IsAlgClosed k]
    {z : Label → M} {t : M} (m : Cover k t z)
    (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M)) (hσ : ∀ g i, σ g (z i) = z (g i))
open KaehlerDifferential
open scoped KaehlerDifferential
variable [CharP M 17] {w : Place k M} {d : Derivation k M M} (hd : d t = t)
    {ω : Ω[M⁄k]} (hw : Holomorphic ω)

namespace Interpolation

include m hd

omit [CharP k 17] [IsAlgClosed k] [CharP M 17] in
theorem poly_span (u : Index) (P : Polynomial k) (hP : P.support ⊆ Ico 1 (21 - weight u)) :
    Polynomial.aeval t P * mon z u ∈
      (Submodule.span k (Set.range (differential k t z))).map (project d z) := by
  rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum,Polynomial.sum_def,sum_mul]
  apply Submodule.sum_mem
  intro i hi
  let q : Mode := ⟨u,i,hP hi⟩
  refine ⟨P.coeff i • differential k t z q,
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self q)),?_⟩
  rw [map_smul,project_apply m hd,Algebra.smul_def,mul_assoc]
  rfl

theorem differential_span : Submodule.span k (Set.range (differential k t z)) =
    holomorphicSpace k M := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    exact differential_regular m q
  intro η hη
  obtain ⟨ρ,hρ⟩ := m.galois
  have he : project d z η ∈
      (Submodule.span k (Set.range (differential k t z))).map (project d z) := by
    change delta z * d.liftKaehlerDifferential η ∈ _
    rw [mul_comm,← reconstruct ρ hρ]
    apply Submodule.sum_mem
    intro u _
    obtain ⟨P,hP,hs⟩ := coordinate_support m ρ hρ hd (show Holomorphic η from hη) u
    rw [← hP]
    exact poly_span m hd u P hs
  obtain ⟨ω,hω,he⟩ := he
  rwa [← project_injective m hd he]

omit hd in
theorem genus : finrank k (holomorphicSpace k M) = 47881 := by
  obtain ⟨d,hd⟩ := m.euler_exists
  rw [← differential_span m hd,finrank_span_eq_card (differential_independent m hd),mode_count]

end Interpolation

end Septic.HasseWitt
