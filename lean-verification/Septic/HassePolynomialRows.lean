import Septic.HasseRatioCurve

/-! Записка 55. §§1, 7. Поперечность любой пары многочленов с заданными редукциями. -/
namespace Septic.HasseWitt
open IntermediateField MvPolynomial
open scoped IntermediateField
variable {R : Type} [CommRing R] {k : Type} [Field k] {g : R →+* k} {P Q : Tri R}
    (hp : MvPolynomial.map g P = X 1 - X 0) (hq : MvPolynomial.map g Q = X 2 - X 0^6)

noncomputable def polyRatio (P : Tri R) : Ratio3 R := ⟨P,1⟩

theorem onCurve_map (g : R →+* k) (P : Tri R) :
    onCurve g P = atThree Polynomial.C Polynomial.X Polynomial.X (Polynomial.X^6)
      (MvPolynomial.map g P) :=
  (eval₂Hom_map_hom g _ Polynomial.C P).symm

include hp hq in
theorem polynomial_rows :
    (polyRatio P).Vanishes g ∧ (polyRatio Q).Vanishes g ∧
    (polyRatio P).Transverse (polyRatio Q) g := by
  simp only [Ratio3.Vanishes,Ratio3.Transverse,polyRatio,map_one,
    onCurve_map,← pderiv_map,hp,hq]
  simp [map_sub,atThree_X]

theorem polyRatio_value {Ω : Type} [Field Ω] (f : R →+* Ω) (a b c : Ω) (P : Tri R) :
    (polyRatio P).value f a b c = atThree f a b c P := by
  rw [Ratio3.value,polyRatio]
  simp

end Septic.HasseWitt
