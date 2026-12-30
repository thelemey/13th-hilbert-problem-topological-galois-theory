import Septic.CostProjectedRank

/-! Записка 60. §§2–3. Суммирование по всем вложениям с оценкой ранга из полной группы характеров. -/
namespace Septic.Cost
open Finset Torus Descent IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {K E : IntermediateField k Ω}
    {U A : Type} [Group U] [CommGroup A] [Finite A] {d : ℕ}
variable {P : Type} [Field P] [Algebra k P] {τ : A →* (P ≃ₐ[k] P)}
    {j : P →ₐ[k] Ω} {n : ℕ} {x : Fin n → P} [IsGalois K Ω]
variable {D : IntermediateField k Ω} [CharZero k] [IsAlgClosed k]

theorem absolute_indices [IsAlgClosed Ω] [CharZero Ω]
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective τ) (hd : Diagonal τ x)
    (hk : K ≤ j.fieldRange) (hs : ∀ a b, j b ∈ K → τ a b = b)
    (hn : ∀ t : Ω ≃ₐ[K] Ω, j.fieldRange.map (overBase K t).toAlgHom = j.fieldRange)
    (he : K ≤ E) (hp : 0 < extensionDegree K E) (hm : Component E j.fieldRange D d) :
    IndexSum A d (extensionDegree K E) ∧ indexGcd A d ∣ extensionDegree K E := by
  obtain ⟨V,H,π,hc,hI,hπ,hg,_⟩ := absolute_projection hi ht hu hd hk hs
  have hh := embedding_indices he hp π hπ H.subtype
    (projected_rank hu hc H.subtype π hI hg hn he hm)
  exact ⟨hh,hh.divides⟩

omit [IsGalois K Ω] [CharZero k] [IsAlgClosed k] in
theorem map_range_of_normal (hf : ∀ t : Ω ≃ₐ[K] Ω, ∀ b, t (j b) ∈ j.fieldRange)
    (t : Ω ≃ₐ[K] Ω) : j.fieldRange.map (overBase K t).toAlgHom = j.fieldRange := by
  ext z
  constructor
  · rintro ⟨_,⟨b,rfl⟩,rfl⟩
    exact hf t b
  rintro ⟨b,rfl⟩
  exact ⟨_,hf t.symm b,t.apply_symm_apply _⟩

end Septic.Cost
