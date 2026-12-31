import Septic.CurveIndexLinearWitnesses
import Septic.CurveIndexLinearDefining
import Septic.CurveIndexLinearTarget

/-! Записка 04. §7, лемма 4. Совместное поле определения уравнений и соотношений размерности. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix MvPolynomial IntermediateField
open scoped Classical Matrix IntermediateField
variable {C₀ E I G : Type} [Field C₀] [Field E] [Algebra C₀ E] [Group G]
    [Fintype I] [DecidableEq I] {σ : G →* (E ≃ₐ[C₀] E)} {R : G →* Matrix I I C₀}
    {P : Ideal (MvPolynomial I C₀)} {d δ : ℕ}

def CutDefined (F : Type) [Field F] [Algebra F C₀] (P : Ideal (MvPolynomial I C₀)) (r : ℕ) :
    Prop :=
  ∀ (M : Type) [Field M] [Algebra C₀ M] [Algebra F M] [IsScalarTower F C₀ M],
    BoundedCoordinates r (vanishingIdeal F (zeroLocus M P)) ∧
    ∀ (e : M ≃ₐ[F] M) (z : I → M), z ∈ zeroLocus M P → e ∘ z ∈ zeroLocus M P

omit [DecidableEq I] in
theorem field_of_definition (hp : P.IsPrime)
    (hr : Algebra.trdeg C₀ (MvPolynomial I C₀ ⧸ P) ≤ ↑(d+1)) :
    ∃ T : Set C₀, T.Finite ∧ ∀ (F : Type) [Field F] [Algebra F C₀],
      T ⊆ Set.range (algebraMap F C₀) → CutDefined F P (d+1) := by
  letI := hp
  obtain ⟨U,hu,hU⟩ := defining_bounds (bounded_coordinates.mpr hr)
  obtain ⟨V,hv,hV⟩ := defining_equations P
  refine ⟨U ∪ V,hu.union hv,?_⟩
  intro F _ _ h M _ _ _ _
  exact ⟨hU F M (Set.subset_union_left.trans h),hV F M (Set.subset_union_right.trans h)⟩

end Septic.CurveIndex
