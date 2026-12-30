import Septic.TorusOrbitCost
import Septic.TorusTransport
import Mathlib.FieldTheory.KrullTopology

/-! Записка 57. §§3–4. Делимость степени произвольной замены базы через все сопряжённые башни. -/
namespace Septic.Torus
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k Ω M : Type} [Field k] [Field Ω] [Field M] [Algebra k Ω] [Algebra k M]
    {K E F : IntermediateField k Ω} {G : Type} [Group G] [Finite G]
    {σ : G →* (M ≃ₐ[k] M)} {V : ValuationSubring M} {n : ℕ} {u : List ℕ}

theorem galois_cost [FiniteDimensional K Ω] [IsGalois K Ω]
    (hc : ConstantUnits k V) (h₂ : (2 : Resid V) ≠ 0)
    (hi : Inertial V σ) (π : Projection G n)
    (j : Ω →ₐ[k] M) (ρ : G →* (Ω ≃ₐ[K] Ω)) (hρ : ∀ g a, j (ρ g a) = σ g (j a))
    (he : K ≤ E) (hr : Route E F u)
    (ht : ∀ τ : Ω ≃ₐ[K] Ω, ∀ g, (∀ a ∈ F, σ g (j (τ a)) = j (τ a)) → π.p g = 0) :
    2 ^ (n-u.sum) ∣ extensionDegree K E := by
  let H := (extendScalars he).fixingSubgroup
  let T := (Ω ≃ₐ[K] Ω) ⧸ H
  letI : MulAction G T := MulAction.compHom T ρ
  rw [degree_eq he,finrank_eq_fixingSubgroup_index]
  change 2 ^ (n-u.sum) ∣ Nat.card T
  apply orbit_cost (T:=T) (u:=u) hc h₂ hi π
  intro t
  obtain ⟨τ,rfl⟩ := QuotientGroup.mk_surjective t
  let f := j.comp (τ.restrictScalars k).toAlgHom
  refine ⟨E.map f,F.map f,?_,hr.map f,?_⟩
  · intro g hg
    have hh : τ⁻¹ * (ρ g * τ) ∈ H := QuotientGroup.eq.mp
      (show (τ : T) = (↑(ρ g * τ) : T) from hg.symm)
    rintro _ ⟨a,ha,rfl⟩
    have hf : ρ g (τ a) = τ a := by
      have hh' : (τ⁻¹ * (ρ g * τ)) a = a := (mem_fixingSubgroup_iff _ _).mp hh a ha
      apply (τ⁻¹).injective
      rw [← AlgEquiv.mul_apply,← AlgEquiv.mul_apply,mul_assoc,hh',
        ← AlgEquiv.mul_apply,inv_mul_cancel]
      rfl
    change σ g (j (τ a)) = j (τ a)
    rw [← hρ,hf]
  intro g hg
  exact ht τ g fun a ha => hg _ ⟨a,ha,rfl⟩

end Septic.Torus
