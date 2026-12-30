import Septic.CostUniformRestriction
import Septic.CostHasComponent
import Septic.CostAbsoluteIndices
import Septic.CostTheoremTwo

/-! Записка 60. §§2–3. Второе доказательство теоремы 2 через абсолютную группу и всю группу характеров. -/
namespace Septic.Cost
open Torus Descent IntermediateField
open scoped Classical IntermediateField
variable {k Ω P G : Type} [Field k] [Field Ω] [Field P] [Algebra k Ω] [Algebra k P]
    [Group G] [Finite G] {ρ : G →* (P ≃ₐ[k] P)} {j : P →ₐ[k] Ω}
    {E : IntermediateField k Ω} {d : ℕ}
variable {A : Type} [CommGroup A] [Finite A] {φ : A →* G} {n : ℕ}
    {x : Fin n → P} [CharZero k] [CharZero Ω]

omit [CharZero Ω] in
theorem FullDescent.component {he : base ρ j ≤ E} (h : FullDescent ρ j he d) :
    ∃ T : IntermediateField k Ω, Component E j.fieldRange T d := by
  let C := fixedField ρ.range
  letI : Algebra C E := (toAuxiliary C j he).toAlgebra
  letI : Algebra C Ω := ((algebraMap E Ω).comp (algebraMap C E)).toAlgebra
  letI : IsScalarTower C E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : P →ₐ[C] Ω := ⟨j.toRingHom,fun _ => rfl⟩
  exact HasModel.component (C:=C) (j:=f) h (fun _ => Iff.rfl) (normal_over he)

theorem original_proof [IsAlgClosed k] [IsAlgClosed Ω] [IsGalois (base ρ j) Ω]
    (hi : AlgebraicIndependent k x) (ht : generated k x = ⊤)
    (hu : Function.Injective ρ) (h : LinearAction ρ x) (hφ : Function.Injective φ)
    (he : base ρ j ≤ E) (hp : 0 < extensionDegree (base ρ j) E)
    (hd : FullDescent ρ j he d) :
    IndexSum A d (extensionDegree (base ρ j) E) ∧
    indexGcd A d ∣ extensionDegree (base ρ j) E := by
  obtain ⟨y,hy,ht',hd'⟩ := diagonalize hi ht
    (show LinearAction (ρ.comp φ) x from fun a => h (φ a))
  obtain ⟨D,hm⟩ := hd.component
  refine absolute_indices hy ht' (hu.comp hφ : Function.Injective (ρ.comp φ)) hd'
    (base_le ρ j) (fun a b hb => fixes_base (φ a) b hb) ?_ he hp hm
  apply map_range_of_normal
  intro t b
  obtain ⟨g,hg⟩ := full_normal t b
  exact ⟨ρ g b,hg.symm⟩

end Septic.Cost
