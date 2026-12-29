import Septic.PointedFunctions

/-! Записка 49, §6. Значения трёх функций на исходном графе.
Все равенства остаются верными при нулевом знаменателе. -/
namespace Septic.Diagram.Pointed
open WeierstrassCurve Affine Cubic Polynomial
variable {M : Type} [Field M] {Q : Quartic M} {q x v u z : M}

theorem den_value (h : (pointed Q).toAffine.Nonsingular u z) :
    value h (denX Q) = 4*Q 0*(u-mateX Q) := by
  rw [denX,map_mul,map_sub,value_scalar,value_X,value_scalar]

theorem num_value (h : (pointed Q).toAffine.Nonsingular u z) (q : M) :
    value h (numX Q q) = 2*q*z-middle Q u := by
  simp only [numX,midX,map_sub,map_mul,map_add,value_scalar,value_X,value_Y,middle]

theorem Graph.den_value [CharZero M] (g : Graph Q q x v u z) (hq : q^2 = Q 0) (hn : q ≠ 0)
    (hx : x ≠ 0) (hv : v^2 = quarticAt Q x) (h : (pointed Q).toAffine.Nonsingular u z) :
    value h (denX Q) = x*value h (numX Q q) := by
  rw [Pointed.den_value,num_value]
  have he := g.zero hq hx hv
  unfold relation at he
  linear_combination x*g.snd - he - mate_mul (show Q 0 ≠ 0 from hq ▸ pow_ne_zero 2 hn)

theorem Graph.numV_value (g : Graph Q q x v u z) (h : (pointed Q).toAffine.Nonsingular u z)
    (he : value h (denX Q) = x*value h (numX Q q)) :
    value h (numV Q q) = 2*q*v*value h (numX Q q)^2 := by
  simp only [numV,map_sub,map_mul,map_pow,value_scalar,value_X,he]
  linear_combination (value h (numX Q q))^2*g.fst

theorem Graph.cleared_value (g : Graph Q q x v u z) (h : (pointed Q).toAffine.Nonsingular u z)
    (he : value h (denX Q) = x*value h (numX Q q))
    {P L : M[X]} (hp : P.natDegree ≤ 4) (hl : L.natDegree ≤ 2) :
    value h (cleared (scalar (pointed Q)) (2*q) P L (denX Q) (numX Q q) (numV Q q)) =
      2*q*(P.eval x+v*L.eval x)*value h (numX Q q)^4 := by
  have hh : (value h).comp (scalar (pointed Q)) = RingHom.id M :=
    RingHom.ext fun a => value_scalar h a
  rw [cleared_map,hh,he,g.numV_value h he,cleared_eval hp hl]

end Septic.Diagram.Pointed
