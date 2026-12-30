import Septic.CurveIndexLinearDominance
import Septic.CurveIndexLinearLength
import Septic.MotionsMatrixBase

/-! Записка 04. §7, лемма 4. Над всеми константами точка удовлетворяет в точности уравнениям цели. -/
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
open Motions Cardinal
variable [Algebra F C₀] [IsScalarTower F C₀ M]
    {v : Fin (d+1) × (Option I ⊕ Fin (d+1)) → C₀}

omit [Algebra F k] [IsScalarTower F k M] in
theorem cut_independent_over_constants {U J H : Type} {y : U → M} {b : J × H → C₀}
    (ht : IsTranscendenceBasis F b)
    (hi : AlgebraicIndependent (cutBase F (algebraMap C₀ M ∘ b)) y) :
    AlgebraicIndependent C₀ y := by
  let D := cutBase F (algebraMap C₀ M ∘ b)
  obtain ⟨r,hr⟩ := cutBase_inside (M:=M) F b
  letI : Algebra D C₀ := r.toAlgebra
  letI := IsScalarTower.of_algebraMap_eq (R:=D) (S:=C₀) (A:=M) fun b => (hr b).symm
  letI : Algebra.IsAlgebraic D C₀ := ⟨fun a => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom D C₀ M) (algebraMap C₀ M).injective]
    exact cutBase_algebraic ht a⟩
  exact hi.extendScalars C₀


omit [DecidableEq I] in
theorem resolved_relations [IsAlgClosed C₀] [IsAlgClosed M]
    (hp : P.IsPrime) (hr : Algebra.trdeg C₀ (MvPolynomial I C₀ ⧸ P) ≤ ↑(d+1))
    (hd : BoundedCoordinates (d+1) (vanishingIdeal F (zeroLocus M P)))
    (ht : IsTranscendenceBasis F v) (ha : A = algebraMap C₀ M ∘ v)
    (hi : AlgebraicIndependent k A) (hq : AlgebraicIndependent F q)
    (hx : x ∈ cutPoints P W q A) :
    RingHom.ker (aeval x : MvPolynomial I C₀ →ₐ[C₀] M) = P := by
  let s (i : Fin (d+1)) : {l : Option I ⊕ Fin (d+1) // l ≠ .inl none} := ⟨.inr i,by simp⟩
  obtain ⟨t,hh⟩ := hx.2.affine_dominance (j:=.inl none) (by simp [cutForms]) hi hp hd
    hx.1 (s:=s) hq (by intro i;simp [s,cutForms])
  rw [ha] at hh
  have hu := cut_independent_over_constants ht hh
  apply variety_generic (fun p h => (mem_zeroLocus_iff.mp hx.1) p h) hr
  have hl := adjoin.mono C₀ (Set.range (x ∘ t)) (Set.range x) (Set.range_comp_subset_range t x)
  have he := trdeg_le_of_injective (inclusion hl) (inclusion hl).injective
  rwa [independent_trdeg hu,mk_fin] at he

end Septic.CurveIndex
