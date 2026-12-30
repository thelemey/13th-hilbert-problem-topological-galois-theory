import Septic.QuarticMotionScale

/-! Записка 62. §4. Специализация семикоренного произведения над кольцом нормирования. -/
namespace Septic.QuarticMotion
open Polynomial
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {D : Derivation k M M}
    {f A B P Q : M[X]} {x : Label → M} {w : M}
open Finset
variable {s : Finset M} {p : M → M}
variable {V : ValuationSubring M} {q : Label → Resid V} {u v z c : M}
variable {i j : Label} {a b : M}

theorem coefficients_reduce (h : ∀ l, Reduces V (x l) (q l)) (n : ℕ) :
    Reduces V ((sevenPolynomial x).coeff n) ((sevenPolynomial q).coeff n) := by
  choose t ht hr using h
  let F : V[X] := ∏ l, (X - C (t l))
  have hs : F.map V.subtype = sevenPolynomial x := by
    simp only [F,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,ht,sevenPolynomial,pointsPolynomial]
  have hu : F.map (IsLocalRing.residue V) = sevenPolynomial q := by
    simp only [F,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,hr,sevenPolynomial,pointsPolynomial]
  refine ⟨F.coeff n,?_,?_⟩
  · rw [← hs,coeff_map]
  rw [← hu,coeff_map]

theorem reduced_equation (h : ∀ l, Reduces V (x l) (q l)) (hx : RootLabels a b z x) :
    ∃ α β γ : Resid V, Reduces V a α ∧ Reduces V b β ∧ Reduces V z γ ∧
      sevenPolynomial q = septic α β γ := by
  have hh (n : ℕ) := coefficients_reduce h n
  simp only [septic_product hx] at hh
  have ha := hh 3
  have hb := hh 2
  have hc := hh 1
  norm_num [septic,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one] at ha hb hc
  refine ⟨_,_,_,ha,hb,hc,?_⟩
  ext n
  apply (hh n).unique
  simp only [septic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
  split_ifs <;> simp only [mul_zero,mul_one,zero_add,add_zero] <;>
    first | exact ha | exact hb | exact hc | exact Reduces.zero V | exact Reduces.one V | omega

end Septic.QuarticMotion
