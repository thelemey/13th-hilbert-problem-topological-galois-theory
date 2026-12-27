import Septic.Composite
import Septic.TowerStep

/-! Записка 39, §§1, 2, 4, 5. K — исходное поле, L/K — расширение
Галуа, E — произвольный этап башни с E ∩ L = K. -/

namespace Septic
open IntermediateField Polynomial
open scoped IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E : IntermediateField k Ω} (L : IntermediateField K Ω)

abbrev stageField (E : IntermediateField k Ω) := adjoin E (L : Set Ω)

def stageValue (E : IntermediateField k Ω) (z : L) : stageField L E :=
  ⟨(z : Ω), subset_adjoin E (L : Set Ω) (show (z : Ω) ∈ (L : Set Ω) from z.property)⟩

theorem stageField_eq (E : IntermediateField k Ω) :
    (stageField L E).restrictScalars k = E ⊔ L.restrictScalars k := by
  rw [stageField, restrictScalars_adjoin_eq_sup]
  exact congrArg (E ⊔ ·) (adjoin_self k (L.restrictScalars k))

theorem base_le : K ≤ L.restrictScalars k :=
  fun a ha => L.algebraMap_mem (⟨a,ha⟩ : K)

theorem stage_inter (h : K ≤ E) (hi : E ⊓ L.restrictScalars k = K) :
    extendScalars h ⊓ L = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  have hm : z ∈ E ⊓ L.restrictScalars k := ⟨hz.1, hz.2⟩
  rw [hi] at hm
  exact mem_bot.mpr ⟨⟨z,hm⟩,rfl⟩

variable [IsGalois K L]

theorem stage_galois (h : K ≤ E) : IsGalois E (stageField L E) :=
  isGalois_composite L (extendScalars h)

variable {L} (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : ∀ g i, ρ g (x i) = x (g • i)) (hx : Function.Injective x)

include hρ in
theorem stage_action (h : K ≤ E) (hi : E ⊓ L.restrictScalars k = K) :
    ∃ π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E),
      ∀ g i, π g (stageValue L E (x i)) = stageValue L E (x (g • i)) := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite K L
  exact composite_action L (extendScalars h) (stage_inter L h hi) ρ x hρ

/-- An arbitrary current field and an arbitrary nonconstant change of
variable of degree < 7. The dependence is tested in the common ambient field. -/
def DependentTriple (E : IntermediateField k Ω) (x : Label → L) (u : Triple) : Prop :=
  ∃ P : Polynomial E, 0 < P.natDegree ∧ P.natDegree < 7 ∧
    ¬ AlgebraicIndependent k ((fun i => aeval (x i : Ω) P) ∘ u)

include hρ hx in
theorem stage_criterion (h : K ≤ E) (hi : E ⊓ L.restrictScalars k = K) (u : Triple) :
    Drops k E (stageField L E) Ω ↔ DependentTriple E x u := by
  haveI := stage_galois L h
  obtain ⟨π,hπ⟩ := stage_action ρ x hρ h hi
  let y := fun i => stageValue L E (x i)
  have hy : Function.Injective y := by
    intro i j he
    exact hx (Subtype.ext (congrArg (fun a : stageField L E => (a : Ω)) he))
  rw [drops_iff_polynomial π Ω hπ hy u]
  unfold DependentTriple
  let f := (stageField L E).val.restrictScalars k
  apply exists_congr
  intro P
  have he : f ∘ ((fun i => aeval (y i) P) ∘ u) = (fun i => aeval (x i : Ω) P) ∘ u := by
    funext j
    exact (aeval_algHom_apply (stageField L E).val (y (u j)) P).symm
  rw [← he, f.algebraicIndependent_iff f.injective]

end Septic
