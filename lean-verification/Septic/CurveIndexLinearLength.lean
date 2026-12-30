import Septic.CurveIndexLinearExpansion
import Septic.CurveIndexLinearDegree

/-! Записка 04. §7, лемма 4. Число решений инвариантной линейной системы. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Matrix MvPolynomial IntermediateField
open scoped Classical Matrix
variable {k M I : Type} [Field k] [Field M] [Algebra k M] [Fintype I] [DecidableEq I]
    {d : ℕ} {W : Matrix I I k} {q : Fin (d+1) → k} {x : I → M}
    {A : Fin (d+1) × (Option I ⊕ Fin (d+1)) → M}
variable {E : Type} [Field E] [Algebra E M] [Algebra k E] [IsScalarTower k E M]
    {a : Fin (d+1) × (Option I ⊕ Fin (d+1)) → E}
variable {C₀ F : Type} [Field C₀] [Field F] [Algebra C₀ E] [Algebra C₀ M] [IsScalarTower C₀ E M]
    [Algebra F k] [Algebra F M] [IsScalarTower F k M]
    {P : Ideal (MvPolynomial I C₀)} {δ : ℕ}

def cutPoints (P : Ideal (MvPolynomial I C₀)) (W : Matrix I I k) (q : Fin (d+1) → k)
    (A : Fin (d+1) × (Option I ⊕ Fin (d+1)) → M) : Set (I → M) :=
  {z | z ∈ zeroLocus M P ∧ Meets (cutForms W q) A z}

theorem cut_length [IsAlgClosed M] (h : SectionDegree P d δ)
    (hi : AlgebraicIndependent k a) (hv : IsUnit W.det) (q : Fin (d+1) → k)
    {b : Fin (d+1) × Option I → M} (hb : AlgebraicIndependent E b)
    (hs : ∀ (e : M ≃ₐ[F] M) (x : I → M), x ∈ zeroLocus M P → e ∘ x ∈ zeroLocus M P) :
    Nat.card (cutPoints P W q (algebraMap E M ∘ a)) = δ := by
  obtain ⟨c,hc,he⟩ := cut_affine (M:=M) hi hv q
  simp only [cutPoints,he]
  exact slice_count h hc hb hs

end Septic.CurveIndex
