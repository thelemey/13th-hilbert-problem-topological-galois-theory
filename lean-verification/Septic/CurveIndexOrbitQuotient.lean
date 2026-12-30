import Septic.CurveIndexOrbitIdeal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Записка 04. §4. Универсальное кольцо упорядоченных корней и его свободные коэффициенты. -/
namespace Septic.CurveIndex
open Finset Polynomial
open scoped Classical
variable {k M R S : Type} [Field k] [Field M] [Algebra k M] [CommRing R] [CommRing S]
    {j : ℕ} {a b : R} {t : Fin 7 → R} {s : M}
variable [Algebra k R]

abbrev RootQuotient (k : Type) [Field k] (j : ℕ) :=
  RootVars k ⧸ sparseIdeal k j

noncomputable def universalLabels (k : Type) [Field k] (j : ℕ) : Fin 7 → RootQuotient k j :=
  fun i => Ideal.Quotient.mk (sparseIdeal k j) (MvPolynomial.X i)

noncomputable def universalCoeffs (k : Type) [Field k] (j : ℕ) (n : ℕ) : RootQuotient k j :=
  Ideal.Quotient.mk (sparseIdeal k j) (rootCoeff k n)

theorem universal_generates (k : Type) [Field k] (j : ℕ) :
    Algebra.adjoin k (Set.range (universalLabels k j)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  have he : MvPolynomial.aeval (universalLabels k j) = Ideal.Quotient.mkₐ k (sparseIdeal k j) := by
    ext i
    rw [MvPolynomial.aeval_X]
    rfl
  rw [he]
  exact top_unique fun a _ => Ideal.Quotient.mk_surjective a

theorem universal_coeff (k : Type) [Field k] (j n : ℕ) :
    (orderedPoly (universalLabels k j)).coeff n = universalCoeffs k j n :=
  (coeff_image (Ideal.Quotient.mkₐ k (sparseIdeal k j)) n).symm

theorem universal_equation [Nontrivial (RootQuotient k j)] (hj : j = 1 ∨ j = 2) :
    orderedPoly (universalLabels k j) =
      sparse j (universalCoeffs k j j) (universalCoeffs k j 0) := by
  rw [← universal_coeff,← universal_coeff]
  apply sparse_of_vanish _ hj
  intro n hn
  rw [universal_coeff,universalCoeffs]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (sparseIdeal_le.mp (le_refl (sparseIdeal k j)) n hn)

noncomputable def universalPair (k : Type) [Field k] (j : ℕ) :=
  twoCoeffs (universalCoeffs k j j) (universalCoeffs k j 0)

theorem universal_descends [Nontrivial (RootQuotient k j)] (hj : j = 1 ∨ j = 2) :
    Descends (Algebra.adjoin k (Set.range (universalPair k j))) (universalLabels k j) univ := by
  let A := Algebra.adjoin k (Set.range (universalPair k j))
  let a : A := ⟨universalCoeffs k j j,Algebra.subset_adjoin ⟨Sum.inl (),rfl⟩⟩
  let b : A := ⟨universalCoeffs k j 0,Algebra.subset_adjoin ⟨Sum.inr (),rfl⟩⟩
  refine ⟨sparse j a b,?_⟩
  change (sparse j a b).map (algebraMap A (RootQuotient k j)) = orderedPoly (universalLabels k j)
  rw [sparse_map,universal_equation hj]
  rfl

end Septic.CurveIndex
