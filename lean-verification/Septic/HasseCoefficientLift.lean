import Septic.HassePolynomialRows
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Записка 55. §7. Все коэффициенты до заданной полной степени и одновременный подъём двух многочленов. -/
namespace Septic.HasseWitt
open MvPolynomial
variable {K : Type} [Field K] {W : ValuationSubring K} {P Q : Tri K} {A B : Tri ℤ}
    {m n : ℕ}

abbrev Terms (m : ℕ) := {i : Fin 3 →₀ ℕ // i.degree ≤ m}

theorem finite_terms (m : ℕ) : Finite (Terms m) := (Finsupp.finite_of_degree_le m).to_subtype

def pairCoefficients {R : Type} [CommRing R] (P Q : Tri R) (m n : ℕ) :
    Terms m ⊕ Terms n → R :=
  Sum.elim (fun i => P.coeff i.val) (fun i => Q.coeff i.val)

theorem lift_polynomial (hp : P.totalDegree ≤ m) (ha : A.totalDegree ≤ m)
    (h : ∀ i : Terms m, Reduces W (P.coeff i.val) ↑(A.coeff i.val : ℤ)) :
    ∃ U : Tri W, MvPolynomial.map W.subtype U = P ∧
      MvPolynomial.map (IsLocalRing.residue W) U = MvPolynomial.map (Int.castRingHom (Resid W)) A := by
  have he (i : Fin 3 →₀ ℕ) : Reduces W (P.coeff i) ↑(A.coeff i : ℤ) := by
    by_cases hi : i.degree ≤ m
    · exact h ⟨i,hi⟩
    have hh := Nat.lt_of_not_ge hi
    rw [coeff_eq_zero_of_totalDegree_lt (hp.trans_lt hh),
      coeff_eq_zero_of_totalDegree_lt (ha.trans_lt hh),Int.cast_zero]
    exact Reduces.zero W
  have hm : P ∈ Set.range (MvPolynomial.map W.subtype) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hx
    obtain ⟨a,ha,_⟩ := he i
    exact ⟨a,ha⟩
  obtain ⟨U,hu⟩ := hm
  refine ⟨U,hu,?_⟩
  ext i
  rw [coeff_map,coeff_map]
  apply Reduces.unique _ (he i)
  exact ⟨U.coeff i,by rw [← coeff_map,hu],rfl⟩

theorem lift_polynomials (hp : P.totalDegree ≤ m) (hq : Q.totalDegree ≤ n)
    (ha : A.totalDegree ≤ m) (hb : B.totalDegree ≤ n)
    (h : ∀ i, Reduces W (pairCoefficients P Q m n i) ↑(pairCoefficients A B m n i : ℤ)) :
    ∃ U Z : Tri W, MvPolynomial.map W.subtype U = P ∧ MvPolynomial.map W.subtype Z = Q ∧
      MvPolynomial.map (IsLocalRing.residue W) U = MvPolynomial.map (Int.castRingHom (Resid W)) A ∧
      MvPolynomial.map (IsLocalRing.residue W) Z = MvPolynomial.map (Int.castRingHom (Resid W)) B := by
  obtain ⟨U,hu,hu'⟩ := lift_polynomial hp ha (fun i => h (.inl i))
  obtain ⟨Z,hz,hz'⟩ := lift_polynomial hq hb (fun i => h (.inr i))
  exact ⟨U,Z,hu,hz,hu',hz'⟩

end Septic.HasseWitt
