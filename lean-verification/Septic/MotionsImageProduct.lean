import Septic.MotionsPencil
import Mathlib.LinearAlgebra.Vandermonde

/-! Записка 61. §4. Коэффициенты произведения и квадрат определителя Вандермонда как симметрические многочлены. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}

section
variable {R S : Type} [CommRing R] [CommRing S]

noncomputable def factorPoly (y : Fin n → R) : R[X] :=
  ∏ i, (X - C (y i))

noncomputable def squareDelta (y : Fin n → R) : R :=
  (Matrix.vandermonde y).det ^ 2

theorem map_factorPoly (g : R →+* S) (y : Fin n → R) :
    (factorPoly y).map g = factorPoly (g ∘ y) := by
  simp only [factorPoly,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C,Function.comp_apply]

theorem map_squareDelta (g : R →+* S) (y : Fin n → R) :
    g (squareDelta y) = squareDelta (g ∘ y) := by
  simp only [squareDelta, Matrix.det_vandermonde,_root_.map_pow,_root_.map_prod,
    _root_.map_sub,Function.comp_apply]

theorem permute_factorPoly (e : Equiv.Perm (Fin n)) (y : Fin n → R) :
    factorPoly (y ∘ e) = factorPoly y :=
  Equiv.prod_comp e (fun i => (X - C (y i)))

theorem permute_squareDelta (e : Equiv.Perm (Fin n)) (y : Fin n → R) :
    squareDelta (y ∘ e) = squareDelta y := by
  have he : Matrix.vandermonde (y ∘ e) = (Matrix.vandermonde y).submatrix e id := by
    ext i j
    rfl
  rw [squareDelta,squareDelta,he,Matrix.det_permute,mul_pow]
  rcases Int.units_eq_one_or e.sign with h|h <;> simp [h]

end

noncomputable def formalValues (n : ℕ) (P : M[X]) (i : Fin n) : MvPolynomial (Fin n) M :=
  aeval (MvPolynomial.X i) P

theorem rename_values (e : Equiv.Perm (Fin n)) (P : M[X]) :
    MvPolynomial.rename e ∘ formalValues n P = formalValues n P ∘ e := by
  funext i
  rw [Function.comp_apply,Function.comp_apply,formalValues,← aeval_algHom_apply,
    MvPolynomial.rename_X]
  rfl

theorem eval_values (x : Fin n → Ω) (P : M[X]) :
    MvPolynomial.aeval x ∘ formalValues n P = (fun i => aeval (x i) P) := by
  funext i
  rw [Function.comp_apply,formalValues,← aeval_algHom_apply,MvPolynomial.aeval_X]

theorem image_symmetric (n : ℕ) (P : M[X]) (j : ℕ) :
    ((factorPoly (formalValues n P)).coeff j).IsSymmetric := by
  intro e
  change (MvPolynomial.rename e).toRingHom _ = _
  rw [← coeff_map,map_factorPoly]
  change (factorPoly (MvPolynomial.rename e ∘ formalValues n P)).coeff j = _
  rw [rename_values,permute_factorPoly]

theorem delta_symmetric (n : ℕ) (P : M[X]) :
    (squareDelta (formalValues n P)).IsSymmetric := by
  intro e
  change (MvPolynomial.rename e).toRingHom _ = _
  rw [map_squareDelta]
  change squareDelta (MvPolynomial.rename e ∘ formalValues n P) = _
  rw [rename_values,permute_squareDelta]

end Septic.Motions
