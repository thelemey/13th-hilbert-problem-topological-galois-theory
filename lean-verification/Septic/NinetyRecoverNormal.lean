import Septic.PriceScalarDegree

/-! Записка 52. §8. Делимость степени при расширении базы композитом с нормальным полем. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
open Descent Price.Scalar
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K Y F : IntermediateField k Ω}

variable {B P : Type} [Field B] [Field P]
    [Algebra B Ω] [Algebra P Ω] [Algebra B P] [IsScalarTower B P Ω]

noncomputable abbrev compositumWith (F : IntermediateField k Ω) (P : Type)
    [Field P] [Algebra P Ω] : IntermediateField k Ω :=
  (adjoin F (Set.range (algebraMap P Ω))).restrictScalars k

theorem mem_compositum (F : IntermediateField k Ω) (x : P) :
    algebraMap P Ω x ∈ compositumWith F P :=
  subset_adjoin F _ (Set.mem_range_self x)

theorem base_compositum (P : Type) [Field P] [Algebra P Ω] (F : IntermediateField k Ω) :
    F ≤ compositumWith F P :=
  fun x hx => (adjoin F (Set.range (algebraMap P Ω))).algebraMap_mem (⟨x,hx⟩ : F)

theorem fix_compositum (σ : Ω ≃ₐ[F] Ω) :
    σ ∈ fix F (compositumWith F P) ↔ ∀ x : P, σ (algebraMap P Ω x) = algebraMap P Ω x := by
  refine ⟨fun h x => h _ (mem_compositum F x),fun h x hx => ?_⟩
  change x ∈ adjoin F (Set.range (algebraMap P Ω)) at hx
  change σ x = x
  induction hx using adjoin_induction with
  | mem x hx => obtain ⟨a,rfl⟩ := hx; exact h _
  | algebraMap a => exact σ.commutes _
  | add a b _ _ ha hb => rw [map_add,ha,hb]
  | mul a b _ _ ha hb => rw [map_mul,ha,hb]
  | inv a _ ha => rw [map_inv₀,ha]

theorem normal_compositum (P : Type) [Field P] [Algebra P Ω] [Algebra B P]
    [IsScalarTower B P Ω] [Normal B P] (h : ∀ a : B, algebraMap B Ω a ∈ F) :
    (fix F (compositumWith F P)).Normal := by
  constructor
  intro σ hs τ
  apply (fix_compositum _).mpr
  intro a
  let μ : Ω ≃ₐ[B] Ω := AlgEquiv.ofRingEquiv (f:=τ.symm.toRingEquiv)
    (fun b => τ.symm.commutes (⟨_,h b⟩ : F))
  have he : τ⁻¹ (algebraMap P Ω a) = algebraMap P Ω (μ.restrictNormal P a) :=
    (μ.restrictNormal_commutes P a).symm
  change τ (σ (τ⁻¹ (algebraMap P Ω a))) = algebraMap P Ω a
  rw [he,(fix_compositum σ).mp hs,← he]
  exact τ.apply_symm_apply _

theorem compositum_dvd [CharZero Ω] [IsAlgClosed Ω] (P : Type)
    [Field P] [Algebra P Ω] [Algebra B P] [IsScalarTower B P Ω] [Normal B P]
    (h : ∀ a : B, algebraMap B Ω a ∈ F) (hy : F ≤ Y)
    (hp : 0 < extensionDegree F Y) :
    extensionDegree (compositumWith F P) Y ∣ extensionDegree F Y := by
  letI := normal_compositum P h
  have hd := Price.Scalar.index_change (base_compositum P F) Y
  have hh : 0 < extensionDegree (compositumWith F P) (compositumWith F P ⊔ Y) := by
    rw [degree_sup]
    exact Price.Scalar.positive (base_compositum P F) hp
  rwa [fix_index le_sup_left hh,fix_index hy hp,degree_sup] at hd

end Septic.Ninety
