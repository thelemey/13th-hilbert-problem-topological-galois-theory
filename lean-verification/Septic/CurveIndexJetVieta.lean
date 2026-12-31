import Septic.CurveIndexJetElementary
import Septic.HamiltonPoints
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Polynomial.Vieta

/-! Записка 04. §7, лемма 4. Восстановление трёх параметров Гамильтона из инвариантов степеней 4, 5, 6. -/
namespace Septic.CurveIndex
open Finset MvPolynomial
open scoped Classical
variable {k E I J H G : Type} [Field k] [Field E] [Algebra k E]
variable [Fintype I] [DecidableEq I] [Fintype J] [Group G] [Fintype G]
    {π : G →* Equiv.Perm J} {R : G →* Matrix I I k} {w : J} {x : J → E} {a : I → E}
    {m : ℕ}
variable {p : I → MvPolynomial J k} {q : MvPolynomial J k} {d r n : ℕ}
    {u : Fin n → I → MvPolynomial J k}
open IntermediateField
variable {D : IntermediateField k E} {t : E}

theorem jet_coefficients {z : Label → E} {α β γ : E} (hz : RootLabels α β γ z)
    (h : ∀ d : ℕ, d ≤ 6 → (univ.val.map z).esymm d ∈ D) :
    ∀ j, ![α,β,γ] j ∈ D := by
  let S := univ.val.map z
  have hc : S.card = 7 := by simp [S]
  have he (l : ℕ) (hl : 1 ≤ l) (hu : l ≤ 7) : (septic α β γ).coeff l ∈ D := by
    have hh := Multiset.prod_X_sub_C_coeff S (k:=l) (by omega)
    rw [hc] at hh
    rw [← septic_product hz]
    have hm : sevenPolynomial z =
        (S.map fun t => Polynomial.X - Polynomial.C t).prod := by
      unfold S
      rw [Multiset.map_map]
      rfl
    rw [hm,hh]
    have h₁ : (-1 : E) ^ (7-l) ∈ D := D.toSubfield.pow_mem (D.neg_mem D.one_mem) (7-l)
    exact D.mul_mem h₁ (h (7-l) (by omega))
  have ha := he 3 (by decide) (by decide)
  have hb := he 2 (by decide) (by decide)
  have hγ := he 1 (by decide) (by decide)
  norm_num [septic,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,
    Polynomial.coeff_one] at ha hb hγ
  intro j
  fin_cases j
  · exact ha
  · exact hb
  · exact hγ

end Septic.CurveIndex
