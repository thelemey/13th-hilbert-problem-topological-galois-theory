import Septic.TorusInertiaSigns
import Septic.TorusUpper

/-! Записка 57. §2. Нижняя оценка для произвольной башни в конечном расширении Галуа поля квадратов. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}
variable {V : ValuationSubring Ω} {x : Fin n → Ω}
variable {y : Fin n → Ω} [CharZero Ω] (ha : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)

variable [IsAlgClosed k] [CharZero k] [FiniteDimensional (generated k x) Ω]
  [IsGalois (generated k x) Ω]
include ha hy

theorem full_inertia :
    let K := generated k x
    ∃ (V : ValuationSubring Ω) (I : Subgroup (Ω ≃ₐ[K] Ω)) (π : Projection I n),
      ConstantUnits k V ∧ (2 : Resid V) ≠ 0 ∧ Inertial V ((overBase K).comp I.subtype) ∧
        ∀ g : I, ∀ i, g.val (y i) = signed (π.p g i) (y i) := by
  intro K
  let L := generated k y
  have he : K ≤ L := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    rw [← hy]
    exact pow_mem (inside k y i).property _
  letI : Algebra.IsAlgebraic L Ω :=
    ⟨fun z => transport_algebraic (RingHom.id Ω)
      (fun a : K => algebraic_mem_of (he a.property)) (Algebra.IsAlgebraic.isAlgebraic (R:=K) z)⟩
  obtain ⟨V,j,hc,hi⟩ := monomial_place (radical_independent ha hy)
  letI : Algebra k (Resid V) := j.toAlgebra
  have h₂ : (2 : Resid V) ≠ 0 := by
    rw [← map_ofNat j 2]
    exact (map_ne_zero _).mpr (by norm_num)
  let I := inertia V (overBase K)
  let σ := (overBase K).comp I.subtype
  have hr : Inertial V σ := inertial_of_all_residues hc
    (all_residues hc (radical_ne ha hy) hi)
  have hf : Fixes σ K := fun g => overBase_fixes K g.val
  have hs (g : I) (i) : σ g (y i ^ 2) = y i ^ 2 := by
    rw [hy]
    exact hf g _ (inside k x i).property
  have hu (b : Bits n) : ∃ g : I, ∀ i, σ g (y i) = signed (b i) (y i) := by
    obtain ⟨g,hg,hb⟩ := inertia_signs ha hy hc hi b
    exact ⟨⟨g,hg⟩,hb⟩
  obtain ⟨π,hπ⟩ := projection_signs (radical_ne ha hy) hs hu
  exact ⟨V,I,π,constants_unit hc,h₂,hr,hπ⟩

theorem normal_bound {u : List ℕ}
    (h : Dominates (generated k x) (generated k y) u) : n ≤ u.sum := by
  let K := generated k x
  obtain ⟨V,I,π,hc,h₂,hr,hπ⟩ := full_inertia ha hy
  let σ := (overBase K).comp I.subtype
  have hf : Fixes σ K := fun g => overBase_fixes K g.val
  have hs (g : I) (i) : σ g (y i) = signed (π.p g i) (y i) := hπ g i
  obtain ⟨E,ht,hl⟩ := h
  refine ht.inertia_bound hc h₂ hr hf π ?_
  intro g hg
  funext i
  apply signed_injective _ (radical_ne ha hy i)
  change signed (π.p g i) (y i) = signed 0 (y i)
  rw [← hs,hg (y i) (hl (inside k y i).property)]
  simp [signed]

end Septic.Torus
