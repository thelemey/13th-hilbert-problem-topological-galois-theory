import Septic.TorusCyclicRank
import Septic.TorusGaloisCost

/-! Записка 57. §§2,4. Степень вспомогательного поля при наличии элементарной абелевой факторгруппы инерции. -/
namespace Septic.Torus
namespace RankMap
section
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}
variable {V : ValuationSubring Ω} {x : Fin n → Ω} {p : ℕ} (ξ : RootCharacter k p)

variable [Fact p.Prime]
include ξ
variable [Finite G] {T : Type} [Finite T] [MulAction G T] {u : List ℕ}

theorem stabilizer_cost (hc : ConstantUnits k V)
    (hi : Inertial V σ) (π : RankMap p G n) (H : Subgroup G)
    (he : ∀ g ∈ H, ∀ a ∈ E, σ g a = a)
    (hr : Route E F u) (ht : ∀ g, (∀ a ∈ F, σ g a = a) → π.p g = 0) :
    p ^ (n-u.sum) ∣ H.index := by
  obtain ⟨m,r,hm,⟨q,hq⟩,s,hs⟩ := π.split H
  have hv : Inertial V (σ.comp H.subtype) := fun g => hi g.val
  have hf : Fixes (σ.comp H.subtype) E := fun g => he g.val g.property
  have hb : r ≤ u.sum := route_bound ξ hr hc hv hf s
    (fun g hg => hs g (ht g.val hg))
  exact (pow_dvd_pow p (show n-u.sum ≤ m by omega)).trans (q.index_dvd H hq)

theorem orbit_cost (hc : ConstantUnits k V)
    (hi : Inertial V σ) (π : RankMap p G n)
    (h : ∀ t : T, ∃ E F : IntermediateField k Ω,
      (∀ g : G, g • t = t → ∀ a ∈ E, σ g a = a) ∧ Route E F u ∧
      ∀ g, (∀ a ∈ F, σ g a = a) → π.p g = 0) :
    p ^ (n-u.sum) ∣ Nat.card T := by
  apply dvd_card_of_stabilizers (G:=G)
  intro t
  obtain ⟨E,F,he,hr,ht⟩ := h t
  exact stabilizer_cost ξ hc hi π _ he hr ht

end

section
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k Ω M : Type} [Field k] [Field Ω] [Field M] [Algebra k Ω] [Algebra k M]
    {K E F : IntermediateField k Ω} {G : Type} [Group G] [Finite G]
    {σ : G →* (M ≃ₐ[k] M)} {V : ValuationSubring M} {n : ℕ} {u : List ℕ}

variable {p : ℕ} [Fact p.Prime] (ξ : RootCharacter k p)
include ξ

theorem galois_cost [FiniteDimensional K Ω] [IsGalois K Ω]
    (hc : ConstantUnits k V)
    (hi : Inertial V σ) (π : RankMap p G n)
    (j : Ω →ₐ[k] M) (ρ : G →* (Ω ≃ₐ[K] Ω)) (hρ : ∀ g a, j (ρ g a) = σ g (j a))
    (he : K ≤ E) (hr : Route E F u)
    (ht : ∀ τ : Ω ≃ₐ[K] Ω, ∀ g, (∀ a ∈ F, σ g (j (τ a)) = j (τ a)) → π.p g = 0) :
    p ^ (n-u.sum) ∣ extensionDegree K E := by
  let H := (extendScalars he).fixingSubgroup
  let T := (Ω ≃ₐ[K] Ω) ⧸ H
  letI : MulAction G T := MulAction.compHom T ρ
  rw [degree_eq he,finrank_eq_fixingSubgroup_index]
  change p ^ (n-u.sum) ∣ Nat.card T
  apply orbit_cost (T:=T) (u:=u) ξ hc hi π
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

end
end RankMap

end Septic.Torus
