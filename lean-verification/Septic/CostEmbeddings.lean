import Septic.CostAllOrbits
import Septic.TorusInertiaSigns

/-! Записка 60. §2. Длина орбиты каждого вложения и стабилизатор его образа в абсолютной группе. -/
namespace Septic.Cost
open Finset Torus Descent IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {K E : IntermediateField k Ω}
    {U A : Type} [Group U] [CommGroup A] [Finite A] {d : ℕ}

def onEmbeddings (ρ : U →* (Ω ≃ₐ[K] Ω)) (L : IntermediateField K Ω) :
    MulAction U (L →ₐ[K] Ω) where
  smul g t := (ρ g).toAlgHom.comp t
  one_smul t := by change (ρ 1).toAlgHom.comp t = t; rw [map_one];rfl
  mul_smul g h t := by
    change (ρ (g*h)).toAlgHom.comp t = (ρ g).toAlgHom.comp ((ρ h).toAlgHom.comp t)
    rw [map_mul];rfl

theorem embedding_stabilizer (ρ : U →* (Ω ≃ₐ[K] Ω)) (L : IntermediateField K Ω)
    (t : L →ₐ[K] Ω) :
    letI := onEmbeddings ρ L
    MulAction.stabilizer U t = t.fieldRange.fixingSubgroup.comap ρ := by
  letI := onEmbeddings ρ L
  ext g
  change (ρ g).toAlgHom.comp t = t ↔ ρ g ∈ t.fieldRange.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro h _ ⟨a,rfl⟩
    exact DFunLike.congr_fun h a
  exact fun h => AlgHom.ext fun a => h _ ⟨a,rfl⟩

set_option synthInstance.maxHeartbeats 150000 in
theorem embedding_indices [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    (he : K ≤ E) (hd : 0 < extensionDegree K E) (π : U →* A)
    (hp : Function.Surjective π) (ρ : U →* (Ω ≃ₐ[K] Ω))
    (h : ∀ τ : Ω ≃ₐ[K] Ω, Group.rank ((((extendScalars he).map τ.toAlgHom).fixingSubgroup.comap ρ).map π) ≤ d) :
    IndexSum A d (extensionDegree K E) := by
  rw [degree_eq he] at hd ⊢
  let L := extendScalars he
  letI : FiniteDimensional K L := Module.finite_of_finrank_pos hd
  letI := onEmbeddings ρ L
  haveI : Finite (L →ₐ[K] Ω) := Fintype.finite (inferInstance : Fintype (L →ₐ[K] Ω))
  rw [← AlgHom.card K L Ω,← Nat.card_eq_fintype_card]
  apply all_orbit_indices π hp
  intro t
  rw [embedding_stabilizer ρ L t]
  let τ := AlgEquiv.ofBijective (t.liftNormal Ω) (AlgHom.normal_bijective K Ω Ω _)
  have heq : t.fieldRange = L.map τ.toAlgHom := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a.val,a.property,t.liftNormal_commutes Ω a⟩
    rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,(t.liftNormal_commutes Ω ⟨a,ha⟩).symm⟩
  rw [heq]
  exact h τ

end Septic.Cost
