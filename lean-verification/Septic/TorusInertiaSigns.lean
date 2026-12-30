import Septic.TorusLiftInertia
import Septic.TorusResidue
import Septic.TorusInertiaBound

/-! Записка 57. §2. Все знаки в инерции конечного нормального надполя. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}
variable {V : ValuationSubring Ω} {x : Fin n → Ω}
variable {y : Fin n → Ω} [CharZero Ω] (ha : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)

def overBase (K : IntermediateField k Ω) : (Ω ≃ₐ[K] Ω) →* (Ω ≃ₐ[k] Ω) where
  toFun g := g.restrictScalars k
  map_one' := rfl
  map_mul' _ _ := rfl

omit [CharZero Ω] in
theorem overBase_fixes (K : IntermediateField k Ω) : Fixes (overBase K) K :=
  fun g a h => g.commutes (⟨a,h⟩ : K)

theorem projection_signs (hy : ∀ i, y i ≠ 0) (h : ∀ g i, σ g (y i ^ 2) = y i ^ 2)
    (hs : ∀ b : Bits n, ∃ g, ∀ i, σ g (y i) = signed (b i) (y i)) :
    ∃ π : Projection G n, ∀ g i, σ g (y i) = signed (π.p g i) (y i) := by
  choose p hp using fun g i => signs_of_square ((map_pow (σ g) (y i) 2).symm.trans (h g i))
  have hm (g f : G) : p (g*f) = p g + p f := by
    funext i
    apply signed_injective _ (hy i)
    change signed (p (g*f) i) (y i) = signed ((p g + p f) i) (y i)
    rw [← hp,map_mul,AlgEquiv.mul_apply,hp f]
    change (σ g).toRingEquiv.toRingHom (signed _ _) = _
    rw [signed_map,Pi.add_apply,add_comm,signed_add]
    exact congrArg (signed _) (hp g i)
  have hu : Function.Surjective p := by
    intro b
    obtain ⟨g,hg⟩ := hs b
    exact ⟨g,funext fun i => signed_injective _ (hy i) ((hp g i).symm.trans (hg i))⟩
  exact ⟨⟨p,hm,hu⟩,hp⟩

include ha hy
variable [FiniteDimensional (generated k x) Ω] [IsGalois (generated k x) Ω]

theorem inertia_signs [Infinite k] [Algebra k (Resid V)]
    (hc : ∀ c, Reduces V (algebraMap k Ω c) (algebraMap k (Resid V) c))
    (hi : Function.Injective (powerValue V y)) (b : Bits n) :
    let K := generated k x
    ∃ g ∈ inertia V (overBase K), ∀ i, g (y i) = signed (b i) (y i) := by
  intro K
  let L := radicals k x y
  let H := L.fixingSubgroup
  obtain ⟨s,hs⟩ := realize ha hy b
  let g := s.liftNormal Ω
  have he (i) : g (y i) = signed (b i) (y i) := by
    have hu := s.liftNormal_commutes Ω (inside K y i)
    rw [hs] at hu
    exact hu.trans (signed_map L.val.toRingHom _ _)
  have hg (a : Ω) (hf : ∀ h ∈ H, overBase K h a = a) (hr : Reduces V a 0) :
      Reduces V (overBase K g a) 0 := by
    have hm : a ∈ L := by
      rw [← IsGalois.fixedField_fixingSubgroup L]
      exact (mem_fixedField_iff _ _).mpr hf
    have hm' : a ∈ generated k y := by
      rw [← radical_eq hy k]
      exact hm
    have ht (i) : overBase K g (y i ^ 2) = y i ^ 2 := by
      rw [hy]
      exact overBase_fixes K g _ (inside k x i).property
    rw [reduces_zero_iff,rational_value (constants_unit hc) (radical_ne ha hy) hi ht hm']
    exact reduces_zero_iff.mp hr
  obtain ⟨h,hh,hu⟩ := lift_inertia hc H g hg
  refine ⟨g*h,hu,fun i => ?_⟩
  rw [AlgEquiv.mul_apply,(mem_fixingSubgroup_iff _ _).mp hh (y i) (inside K y i).property,he]

end Septic.Torus
