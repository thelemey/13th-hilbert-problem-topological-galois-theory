import Septic.ClearedSection
import Septic.CubicEvaluationMap
import Septic.PointedSheet

/-! Записка 49, §6. В координатном кольце отмеченной кубики
x = D/N и 2qv = S/N². Веса D,N,S равны не более 2,3,6.
У разности S−2q²N² вес не выше пяти. -/
namespace Septic.Diagram.Pointed
open WeierstrassCurve Affine Cubic
noncomputable section
variable {M : Type} [Field M] {Q : Quartic M} {q : M}

def denX (Q : Quartic M) :=
  scalar (pointed Q) (4*Q 0) * (coordX (pointed Q) - scalar (pointed Q) (mateX Q))

def midX (Q : Quartic M) :=
  scalar (pointed Q) (Q 1)*coordX (pointed Q)+scalar (pointed Q) (2*Q 3*Q 0)

def numX (Q : Quartic M) (q : M) :=
  scalar (pointed Q) (2*q)*coordY (pointed Q)-midX Q

def numV (Q : Quartic M) (q : M) :=
  coordX (pointed Q)*denX Q^2 - scalar (pointed Q) (Q 1)*denX Q*numX Q q -
  scalar (pointed Q) (2*Q 0)*numX Q q^2

theorem den_bound (Q : Quartic M) : Cubic.weight (denX Q) ≤ 2 :=
  weight_scale _ (weight_sub (weight_X _).le (weight_scalar _ _).le)

theorem mid_bound (Q : Quartic M) : Cubic.weight (midX Q) ≤ 2 :=
  weight_add (weight_scale _ (weight_X _).le) (weight_scalar _ _).le

theorem num_bound (Q : Quartic M) (q : M) : Cubic.weight (numX Q q) ≤ 3 :=
  weight_sub (weight_scale _ (weight_Y _).le) (mid_bound Q)

theorem lower_bound (Q : Quartic M) :
    Cubic.weight (coordX (pointed Q)^3-coordY (pointed Q)^2) ≤ 4 := by
  let W := pointed Q
  have he : coordX W^3-coordY W^2 = scalar W (-W.a₂)*coordX W^2 +
      scalar W (-W.a₄)*coordX W + scalar W (-W.a₆) := by
    have hh := cubic_eq W
    rw [show W.a₁ = 0 from rfl,show W.a₃ = 0 from rfl,map_zero,zero_mul,add_zero,zero_mul,
      add_zero] at hh
    rw [map_neg,map_neg,map_neg]
    linear_combination -hh
  change Cubic.weight (coordX W^3-coordY W^2) ≤ 4
  rw [he]
  exact weight_add (weight_add (weight_scale _ (weight_power (weight_X W).le 2))
    (weight_scale _ (weight_X W).le)) (weight_scalar _ _).le

set_option maxHeartbeats 600000 in
theorem numV_bound (hq : q^2 = Q 0) :
    Cubic.weight (numV Q q - scalar (pointed Q) (2*Q 0)*numX Q q^2) ≤ 5 := by
  let W := pointed Q
  let X := coordX W
  let Y := coordY W
  let e := scalar W (4*Q 0)
  let a := scalar W (2*q)
  let b := scalar W (mateX Q)
  have he : a^2 = e := by
    unfold a e
    rw [← map_pow,mul_pow,hq,show (2:M)^2 = 4 by norm_num]
  have hh : numV Q q - scalar W (2*Q 0)*numX Q q^2 =
      scalar W ((4*Q 0)^2)*(X^3-Y^2) +
      scalar W (-(4*Q 0)^2*mateX Q)*X*(X+X-b) +
      scalar W (4*Q 0)*midX Q*(numX Q q+a*Y) -
      scalar W (Q 1)*denX Q*numX Q q := by
    have ht : scalar W (2*Q 0)+scalar W (2*Q 0) = e := by
      rw [← map_add]
      unfold e
      congr 1
      ring
    rw [map_mul (scalar W) (-((4*Q 0)^2)) (mateX Q),map_neg]
    simp only [map_pow]
    change X*(e*(X-b))^2-scalar W (Q 1)*denX Q*numX Q q -
      scalar W (2*Q 0)*(a*Y-midX Q)^2-scalar W (2*Q 0)*(a*Y-midX Q)^2 =
      e^2*(X^3-Y^2)+(-e^2*b)*X*(X+X-b)+e*midX Q*((a*Y-midX Q)+a*Y)-
      scalar W (Q 1)*denX Q*numX Q q
    linear_combination -e*Y^2*he - (a*Y-midX Q)^2*ht
  change Cubic.weight (numV Q q - scalar W (2*Q 0)*numX Q q^2) ≤ 5
  rw [hh]
  exact weight_sub (weight_add (weight_add (weight_scale _ (lower_bound Q))
      (weight_product (weight_scale _ (weight_X W).le)
        (weight_sub (weight_add (weight_X W).le (weight_X W).le) (weight_scalar W _).le)))
      (weight_product (weight_scale _ (mid_bound Q))
        (weight_add (num_bound Q q) (weight_scale _ (weight_Y W).le))))
    (weight_product (weight_scale _ (den_bound Q)) (num_bound Q q))

end
end Septic.Diagram.Pointed
