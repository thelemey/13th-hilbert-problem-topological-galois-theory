import Septic.QuarticShift

/-! Записка 47. Однородная форма гессиана и его согласованность
с формулой для отмеченной точки, в том числе в карте бесконечности. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {P Q : Quartic M}
    {a b c d x y : M}

def binaryQ (Q : Quartic R) (x y : R) :=
  Q 0*y^4 + Q 1*x*y^3 + Q 2*x^2*y^2 + Q 3*x^3*y + Q 4*x^4

def hessianQ (Q : Quartic R) : Quartic R :=
  ![8*Q 0*Q 2 - 3*Q 1^2,24*Q 0*Q 3 - 4*Q 1*Q 2,
    48*Q 0*Q 4 + 6*Q 1*Q 3 - 4*Q 2^2,24*Q 1*Q 4 - 4*Q 2*Q 3,8*Q 2*Q 4 - 3*Q 3^2]

def binaryMu (Q : Quartic M) (x y : M) :=
  binaryQ (hessianQ Q) x y ^ 2 / (invariantI Q * binaryQ Q x y ^ 2)

theorem binary_affine (Q : Quartic R) (x : R) :
    binaryQ Q x 1 = quarticAt Q x := by simp [binaryQ,quarticAt]

theorem hessian_affine (Q : Quartic R) (x : R) :
    binaryQ (hessianQ Q) x 1 = quarticHessian Q x := by
  simp [binaryQ,hessianQ,quarticHessian,quarticAt,quarticD,quarticDD]
  ring

theorem mu_affine (Q : Quartic M) (x : M) : binaryMu Q x 1 = muInvariant Q x := by
  rw [binaryMu,hessian_affine,binary_affine]; rfl

theorem binary_homogeneous (Q : Quartic R) (x y s : R) :
    binaryQ Q (s*x) (s*y) = s^4 * binaryQ Q x y := by unfold binaryQ; ring

theorem mu_homogeneous (Q : Quartic M) (x y : M) {s : M} (hs : s ≠ 0) :
    binaryMu Q (s*x) (s*y) = binaryMu Q x y := by
  rw [binaryMu,binaryMu,binary_homogeneous,binary_homogeneous,mul_pow,mul_pow,
    mul_left_comm (invariantI Q),mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ hs))]

theorem mu_to_affine (Q : Quartic M) (hy : y ≠ 0) :
    binaryMu Q x y = muInvariant Q (x/y) := by
  rw [← mu_homogeneous Q x y (inv_ne_zero hy),inv_mul_cancel₀ hy,mu_affine,div_eq_inv_mul]

end Septic.Diagram
