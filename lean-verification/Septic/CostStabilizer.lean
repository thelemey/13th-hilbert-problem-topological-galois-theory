import Septic.CostIndices
import Septic.TorusPrimeCost

/-! Записка 60. §§2–3. Ранг образа каждого стабилизатора и сумма индексов в конечном расширении Галуа. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {A : Type} [CommGroup A] [Finite A] {G : Type} [Group G] [Finite G]
    {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {u : List ℕ}

section
variable {σ : G →* (Ω ≃ₐ[k] Ω)} {V : ValuationSubring Ω}

theorem image_rank (hc : ConstantUnits k V) (hi : Inertial V σ)
    (π : G →* A) (H : Subgroup G) (he : ∀ g ∈ H, ∀ a ∈ E, σ g a = a)
    (hr : Route E F u) (ht : ∀ g, (∀ a ∈ F, σ g a = a) → π g = 1) :
    Group.rank (H.map π) ≤ u.sum := by
  apply SmallQuotients.rank
  intro p hp n q
  obtain ⟨ξ⟩ := root_character k p
  let f := π.subgroupMap H
  let s : RankMap p H n := {
    p := q.p ∘ f
    mul := fun g h => by rw [Function.comp_apply,map_mul,q.mul];rfl
    onto := q.onto.comp (π.subgroupMap_surjective H) }
  have hv : Inertial V (σ.comp H.subtype) := fun g => hi g.val
  have hf : Fixes (σ.comp H.subtype) E := fun g => he g.val g.property
  apply RankMap.route_bound ξ hr hc hv hf s
  intro g hg
  have heq : f g = 1 := Subtype.ext (ht g.val hg)
  exact (congrArg q.p heq).trans q.one

theorem orbit_sum {T : Type} [Finite T] [MulAction G T]
    (hc : ConstantUnits k V) (hi : Inertial V σ)
    (π : G →* A) (hp : Function.Surjective π)
    (h : ∀ t : T, ∃ E F : IntermediateField k Ω,
      (∀ g : G, g • t = t → ∀ a ∈ E, σ g a = a) ∧ Route E F u ∧
      ∀ g, (∀ a ∈ F, σ g a = a) → π g = 1) :
    IndexSum A u.sum (Nat.card T) := by
  apply orbit_indices (G:=G) π hp
  intro t
  obtain ⟨E,F,he,hr,ht⟩ := h t
  exact image_rank hc hi π _ he hr ht

end

variable {M : Type} [Field M] [Algebra k M] {σ : G →* (M ≃ₐ[k] M)} {V : ValuationSubring M}

theorem galois_indices [FiniteDimensional K Ω] [IsGalois K Ω]
    (hc : ConstantUnits k V)
    (hi : Inertial V σ) (π : G →* A) (hp : Function.Surjective π)
    (j : Ω →ₐ[k] M) (ρ : G →* (Ω ≃ₐ[K] Ω)) (hρ : ∀ g a, j (ρ g a) = σ g (j a))
    (he : K ≤ E) (hr : Route E F u)
    (ht : ∀ τ : Ω ≃ₐ[K] Ω, ∀ g, (∀ a ∈ F, σ g (j (τ a)) = j (τ a)) → π g = 1) :
    IndexSum A u.sum (extensionDegree K E) := by
  let H := (extendScalars he).fixingSubgroup
  let T := (Ω ≃ₐ[K] Ω) ⧸ H
  letI : MulAction G T := MulAction.compHom T ρ
  rw [degree_eq he,finrank_eq_fixingSubgroup_index]
  change IndexSum A u.sum (Nat.card T)
  apply orbit_sum (T:=T) (u:=u) hc hi π hp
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

end Septic.Cost
