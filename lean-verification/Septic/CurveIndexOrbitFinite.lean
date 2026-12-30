import Septic.CurveIndexOrbitQuotient
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Записка 04. §4. Конечность морфизма к плоскости коэффициентов и размерность конуса. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {k M R S : Type} [Field k] [Field M] [Algebra k M] [CommRing R] [CommRing S]
    {j : ℕ} {a b : R} {t : Fin 7 → R} {s : M}
variable [Algebra k R]

theorem universal_finite [Nontrivial (RootQuotient k j)] (hj : j = 1 ∨ j = 2) :
    Module.Finite (Algebra.adjoin k (Set.range (universalPair k j))) (RootQuotient k j) := by
  let A := Algebra.adjoin k (Set.range (universalPair k j))
  let t := universalLabels k j
  let B := Algebra.adjoin A (Set.range t)
  have he : B = ⊤ := by
    have hh : ⊤ ≤ B.restrictScalars k := by
      rw [← universal_generates k j]
      exact Algebra.adjoin_le (fun _ hx => Algebra.subset_adjoin (R:=A) hx)
    exact top_unique fun _ hx => hh hx
  have hi : ∀ a ∈ Set.range t, IsIntegral A a := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨p,hp,ha,_⟩ := (universal_descends (k:=k) hj).equation (mem_univ i)
    exact ⟨p,hp,ha⟩
  have hf : B.toSubmodule.FG := fg_adjoin_of_finite (Set.finite_range t) hi
  rw [he] at hf
  exact Module.finite_def.mpr hf

theorem universal_independent (hj : j = 1 ∨ j = 2)
    (he : orderedPoly t = sparse j a b) (hi : AlgebraicIndependent k (twoCoeffs a b)) :
    AlgebraicIndependent k (universalPair k j) := by
  let ψ := Ideal.Quotient.liftₐ (sparseIdeal k j) (MvPolynomial.aeval t)
    (fun p hp => RingHom.mem_ker.mp (sparse_vanish he hp))
  have hc (n : ℕ) : ψ (universalCoeffs k j n) = (sparse j a b).coeff n := by
    rw [← he]
    exact coeff_eval t n
  have hu : ψ ∘ universalPair k j = twoCoeffs a b := by
    funext i
    cases i with
    | inl u =>
      change ψ (universalCoeffs k j j) = a
      rw [hc,sparse_coeff]
      simp [show j ≠ 7 by omega,show j ≠ 0 by omega]
    | inr u =>
      change ψ (universalCoeffs k j 0) = b
      rw [hc,sparse_coeff]
      simp [show 0 ≠ j by omega]
  apply AlgebraicIndependent.of_comp ψ
  rwa [hu]

theorem universal_dimension [IsDomain (RootQuotient k j)]
    (hj : j = 1 ∨ j = 2) (hi : AlgebraicIndependent k (universalPair k j)) :
    Algebra.trdeg k (RootQuotient k j) = 2 := by
  letI := universal_finite (k:=k) hj
  have he : Cardinal.mk (Unit ⊕ Unit) = 2 := by simp
  rw [← he]
  exact le_antisymm ((Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range (universalPair k j))).trans
    Cardinal.mk_range_le) hi.cardinalMk_le_trdeg

end Septic.CurveIndex
