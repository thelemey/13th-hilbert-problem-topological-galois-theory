import Septic.CurveIndexLinearNormalizeCut
import Septic.CurveIndexLinearExchange
import Mathlib.RingTheory.Nullstellensatz

/-! Записка 04. §7, лемма 4. Число точек сечения по геометрическому определению степени. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset MvPolynomial
open scoped Classical
variable {C₀ k E F M I : Type} [Field C₀] [Field k] [Field E] [Field F] [Field M]
    [Algebra C₀ M] [Algebra k E] [Algebra k M] [Algebra E M] [IsScalarTower k E M]
    [Algebra C₀ E] [IsScalarTower C₀ E M] [Algebra F k] [Algebra F M] [IsScalarTower F k M]
    [Fintype I] {d δ : ℕ} {P : Ideal (MvPolynomial I C₀)}

/-- d общих гиперплоскостей и ещё одна общая линейная форма для нормировки. -/
def SectionDegree (P : Ideal (MvPolynomial I C₀)) (d δ : ℕ) : Prop :=
  0 < δ ∧ ∀ (M : Type) [Field M] [Algebra C₀ M] [IsAlgClosed M]
    (B : Fin (d+1) × I → M), AlgebraicIndependent C₀ B →
    Nat.card {x : I → M | x ∈ zeroLocus M P ∧ projectiveSlice B x} = δ

theorem affine_count_of_degree [IsAlgClosed M] (h : SectionDegree P d δ)
    {A : Fin (d+1) × Option I → M} (ha : AlgebraicIndependent C₀ A) :
    Nat.card {x : I → M | x ∈ zeroLocus M P ∧ affineSlice A x} = δ := by
  have he (x : I → M) : affineSlice A x ↔ projectiveSlice (normalRows A) x :=
    normal_rows_slice (ha.ne_zero _)
  simp only [he]
  exact h.2 M _ (normal_rows_independent ha)

omit [Algebra k E] [Algebra k M] [Algebra E M] [IsScalarTower k E M]
    [Algebra C₀ E] [IsScalarTower C₀ E M] [Algebra F k] [IsScalarTower F k M] in
theorem slice_transport {A B : Fin (d+1) × Option I → M} {x : I → M} (σ : M ≃ₐ[F] M)
    (he : ∀ p, σ (A p) = B p) (h : affineSlice A x) : affineSlice B (σ ∘ x) := by
  intro i
  simpa only [map_add,map_sum,map_mul,map_zero,he,Function.comp_apply] using congrArg σ (h i)

theorem slice_count [IsAlgClosed M] (h : SectionDegree P d δ)
    {a : Fin (d+1) × Option I → E} {b : Fin (d+1) × Option I → M}
    (ha : AlgebraicIndependent k a) (hb : AlgebraicIndependent E b)
    (hs : ∀ (e : M ≃ₐ[F] M) (x : I → M), x ∈ zeroLocus M P → e ∘ x ∈ zeroLocus M P) :
    Nat.card {x : I → M | x ∈ zeroLocus M P ∧ affineSlice (algebraMap E M ∘ a) x} = δ := by
  let A := algebraMap E M ∘ a
  obtain ⟨σ,hσ⟩ := independent_replace ha hb
  have hi (p) : σ.symm (b p) = A p := (σ.symm_apply_eq).mpr (hσ p).symm
  let e : {x : I → M | x ∈ zeroLocus M P ∧ affineSlice A x} ≃
      {x : I → M | x ∈ zeroLocus M P ∧ affineSlice b x} := {
    toFun x := ⟨σ ∘ x.val,hs (σ.restrictScalars F) _ x.property.1,
      slice_transport (A:=A) σ hσ x.property.2⟩
    invFun y := ⟨σ.symm ∘ y.val,hs (σ.symm.restrictScalars F) _ y.property.1,
      slice_transport σ.symm hi y.property.2⟩
    left_inv x := Subtype.ext (funext fun _ => σ.symm_apply_apply _)
    right_inv y := Subtype.ext (funext fun _ => σ.apply_symm_apply _) }
  exact (Nat.card_congr e).trans (affine_count_of_degree h
    (hb.restrictScalars (algebraMap C₀ E).injective))

end Septic.CurveIndex
