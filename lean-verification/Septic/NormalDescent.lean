import Septic.IndependentAction
import Septic.Simple
import Mathlib.FieldTheory.Galois.Infinite

/-! Записка 42, §4. Спуск включения через расширение констант.
Достаточно тривиальности центра группы Галуа. -/
namespace Septic
open IntermediateField

theorem centerless_A7 {G : Type} [Group G] (ρ : A7 ≃* G)
    {g : G} (h : ∀ t, t*g = g*t) : g = 1 := by
  have hh : ρ.symm g ∈ Subgroup.center A7 := by
    apply Subgroup.mem_center_iff.mpr
    intro t
    apply ρ.injective
    rw [map_mul,map_mul,ρ.apply_symm_apply,h]
  rw [alternatingGroup.center_eq_bot (by simp [Label]),Subgroup.mem_bot] at hh
  exact ρ.symm.injective (hh.trans (map_one ρ.symm).symm)

variable {C E M Ω : Type} [Field C] [Field E] [Field M] [Field Ω]
    [Algebra C E] [Algebra C Ω] [Algebra E Ω] [IsScalarTower C E Ω]

theorem commute_over_constants (N : IntermediateField E Ω) [Normal E N]
    (σ τ : Ω ≃ₐ[E] Ω) (hs : σ ∈ fixingSubgroup N)
    (ht : ∀ z, IsAlgebraic C z → τ z = z)
    (x : Ω) (hx : x ∈ adjoin N (algebraicClosure C Ω : Set Ω)) :
    τ (σ x) = σ (τ x) := by
  have hs' := (mem_fixingSubgroup_iff _ _).mp hs
  induction hx using adjoin_induction with
  | mem z hz =>
    have ha := mem_algebraicClosure_iff.mp (show z ∈ algebraicClosure C Ω from hz)
    have hb : IsAlgebraic C (σ z) := ha.algHom (σ.restrictScalars C).toAlgHom
    rw [ht z ha,ht _ hb]
  | algebraMap a =>
    have hh : τ (algebraMap N Ω a) ∈ N := by
      rw [← τ.restrictNormal_commutes N]
      exact (τ.restrictNormal N a).property
    rw [hs' (algebraMap N Ω a) a.property,hs' _ hh]
  | add z w _ _ hz hw => rw [map_add,map_add,map_add,map_add,hz,hw]
  | inv z _ hz => rw [map_inv₀,map_inv₀,map_inv₀,map_inv₀,hz]
  | mul z w _ _ hz hw => rw [map_mul,map_mul,map_mul,map_mul,hz,hw]

variable [Algebra C M] [Algebra E M] [IsScalarTower C E M] [Algebra M Ω]
    [IsScalarTower C M Ω] [IsScalarTower E M Ω] [IsGalois E Ω] [CharZero C] [Normal E M]

theorem normal_descent (N : IntermediateField E Ω) [Normal E N]
    (hc : algebraicClosure C M = ⊥)
    (hcenter : ∀ g : M ≃ₐ[E] M, (∀ t, t*g = g*t) → g = 1)
    (h : ∀ z : M, algebraMap M Ω z ∈ adjoin N (algebraicClosure C Ω : Set Ω)) :
    ∀ z : M, algebraMap M Ω z ∈ N := by
  intro z
  rw [← InfiniteGalois.fixedField_fixingSubgroup N,mem_fixedField_iff]
  intro σ hs
  have he : σ.restrictNormal M = 1 := by
    apply hcenter
    intro t
    obtain ⟨τ,hm,ht⟩ := independent_constants (Ω := Ω) hc t
    apply AlgEquiv.ext
    intro a
    apply (algebraMap M Ω).injective
    change algebraMap M Ω (t (σ.restrictNormal M a)) =
      algebraMap M Ω (σ.restrictNormal M (t a))
    rw [← hm,σ.restrictNormal_commutes,σ.restrictNormal_commutes,← hm]
    exact commute_over_constants N σ τ hs ht _ (h a)
  rw [← σ.restrictNormal_commutes M,he]
  rfl

end Septic
