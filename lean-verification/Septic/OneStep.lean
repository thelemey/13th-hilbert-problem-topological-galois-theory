import Septic.SmallField
import Mathlib.FieldTheory.PrimitiveElement

/-! Записки 02, 39. Теорема об одном шаге над произвольным полем E.
Элемент, изменяющий пересечение с M, разрешено искать во внешнем Ω. -/
namespace Septic
open IntermediateField Polynomial MulAction
open scoped IntermediateField

/-- Under a finite group action on a field one element has exactly
the kernel of the action as its stabilizer. -/
theorem detecting_element (G D : Type) [Group G] [Finite G] [Field D]
    [MulSemiringAction G D] :
    ∃ z : D, ∀ g : G, g • z = z → ∀ y : D, g • y = y := by
  let F := FixedPoints.subfield G D
  obtain ⟨z,hz⟩ := Field.exists_primitive_element (FixedPoints.subfield G D) D
  refine ⟨z,fun g hg y => ?_⟩
  let σ : D ≃ₐ[F] D := MulSemiringAction.toAlgEquiv F D g
  have he : σ ∈ stabilizer (D ≃ₐ[F] D) z := hg
  change F⟮z⟯ = ⊤ at hz
  rw [← fixing_simple F z, hz, fixingSubgroup_top, Subgroup.mem_bot] at he
  exact DFunLike.congr_fun he y

variable {E M k : Type} [Field E] [Field M] [Field k]
    [Algebra E M] [Algebra k E] [Algebra k M] [IsScalarTower k E M]
    [IsGalois E M] (ρ : A7 ≃* (M ≃ₐ[E] M))

/-- The extension M/E has a primitive element algebraic over a field
of at most two parameters as soon as it has a faithful compression. -/
theorem primitive_of_compression (h : HasCompression k ρ) :
    ∃ F : IntermediateField k E, Algebra.trdeg k F < 3 ∧
      ∃ z : M, IsAlgebraic F z ∧ E⟮z⟯ = ⊤ := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  obtain ⟨D,hd,hs,hf⟩ := h
  letI := restrictAction ρ.toMonoidHom D hs
  obtain ⟨z,hz⟩ := detecting_element A7 D
  have hs' (σ : M ≃ₐ[E] M) : ∀ a ∈ D, σ a ∈ D := by
    obtain ⟨g,rfl⟩ := ρ.surjective σ
    exact hs g
  refine ⟨_, (trdeg_intersection_le E D).trans_lt hd, z,
    algebraic_over_intersection D hs' z.property, ?_⟩
  have he : E⟮(z : M)⟯.fixingSubgroup = ⊥ := by
    apply eq_bot_iff.mpr
    intro σ hσ
    obtain ⟨g,rfl⟩ := ρ.surjective σ
    have hg : g • z = z := Subtype.ext ((mem_fixingSubgroup_iff _ _).mp hσ z
      (mem_adjoin_simple_self E (z : M)))
    have hh := hf g (fun a ha => congrArg Subtype.val (hz g hg ⟨a,ha⟩))
    rw [hh, map_one]
    exact Subgroup.one_mem _
  rw [← IsGalois.fixedField_fixingSubgroup E⟮(z : M)⟯, he,
    ← fixingSubgroup_top, IsGalois.fixedField_fixingSubgroup]

variable (Ω : Type) [Field Ω] [Algebra E Ω] [Algebra M Ω] [IsScalarTower E M Ω]

/-- At the current stage E, some admissible step E(x) in Ω intersects
M outside E. Nothing requires x itself to lie in M. -/
def Drops (k E M Ω : Type) [Field k] [Field E] [Field M] [Field Ω]
    [Algebra k E] [Algebra E M] [Algebra E Ω] [Algebra M Ω] [IsScalarTower E M Ω] : Prop :=
  ∃ F : IntermediateField k E, Algebra.trdeg k F < 3 ∧
    ∃ x : Ω, IsAlgebraic F x ∧
      ∃ z : M, z ∉ (⊥ : IntermediateField E M) ∧ algebraMap M Ω z ∈ E⟮x⟯

theorem drops_iff_compression : Drops k E M Ω ↔ HasCompression k ρ := by
  rw [compression_iff_small]
  constructor
  · rintro ⟨F,hd,x,hx,z,hz,hm⟩
    exact ⟨F,hd,descend_step F hx hz hm⟩
  · rintro ⟨F,hd,z,hz,ha⟩
    exact ⟨F,hd,algebraMap M Ω z, ha.algHom (IsScalarTower.toAlgHom F M Ω),
      z,hz,mem_adjoin_simple_self E _⟩

/-- A step need only move the intersection. Its replacement yields
the whole splitting field in one admissible step. -/
theorem primitive_of_drop (ρ : A7 ≃* (M ≃ₐ[E] M)) (h : Drops k E M Ω) :
    ∃ F : IntermediateField k E, Algebra.trdeg k F < 3 ∧
      ∃ z : M, IsAlgebraic F z ∧ E⟮z⟯ = ⊤ :=
  primitive_of_compression ρ ((drops_iff_compression ρ Ω).mp h)

include ρ in
theorem drops_iff_polynomial {x : Label → M} (hρ : ∀ g i, ρ g (x i) = x (g • i))
    (hx : Function.Injective x) (u : Triple) :
    Drops k E M Ω ↔
      ∃ P : E[X], 0 < P.natDegree ∧ P.natDegree < 7 ∧
        ¬ AlgebraicIndependent k ((fun i => aeval (x i) P) ∘ u) :=
  (drops_iff_compression ρ Ω).trans (compression_iff_polynomial ρ hρ hx u)

end Septic
