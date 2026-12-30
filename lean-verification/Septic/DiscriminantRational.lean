import Septic.DiscriminantConstant

/-! Записка 61, §5. Стационарность рациональной функции независимой
переменной влечёт стационарность каждого нуля её числителя. -/
namespace Septic.Motions
open Polynomial
variable {k M A : Type} [Field k] [Field M] [Field A]
    [Algebra k M] [Algebra k A] [Algebra M A]
    {D : Derivation k M M} {d : Derivation k A A} {P Q : M[X]} {t u : A}

theorem diff_parameter (h : ExtendsDerivation D d) (ht : d t = 0) (P : M[X]) :
    d (aeval t P) = aeval t (diff D P) := by
  have he : diff d (P.map (algebraMap M A)) = (diff D P).map (algebraMap M A) := by
    ext i
    rw [coeff_diff,coeff_map,coeff_map,coeff_diff,h]
  rw [← eval_map_algebraMap,diff_eval,ht,mul_zero,add_zero,he,eval_map_algebraMap]

theorem invariant_rational (h : ExtendsDerivation D d) (ht : d t = 0)
    (ht' : Transcendental M t) (hu : d u = 0)
    (hc : IsCoprime P Q) (hm : Q.Monic) (he : aeval t P = u * aeval t Q) :
    diff D P = 0 ∧ diff D Q = 0 := by
  have hd := congrArg d he
  rw [diff_parameter h ht,Derivation.leibniz,hu,smul_zero,add_zero,
    smul_eq_mul,diff_parameter h ht] at hd
  apply invariant_reduced hc hm
  apply transcendental_iff_injective.mp ht'
  rw [aeval_mul,aeval_mul,hd,he]
  ring

theorem stationary_zero [CharZero M] (h : ExtendsDerivation D d) (ht : d t = 0)
    (ht' : Transcendental M t) (hu : d u = 0) (hn : u ≠ 0)
    (hc : IsCoprime P Q) (hm : Q.Monic) (he : aeval t P = u * aeval t Q)
    {B : Type} [Field B] [Algebra k B] [Algebra M B] {δ : Derivation k B B}
    (hδ : ExtendsDerivation D δ) {b : B} (hb : aeval b P = 0) : δ b = 0 := by
  have hp : P ≠ 0 := by
    intro hz
    rw [hz,map_zero] at he
    have hq := (mul_eq_zero.mp he.symm).resolve_left hn
    exact hm.ne_zero ((transcendental_iff_injective.mp ht') (hq.trans (map_zero _).symm))
  exact invariant_root hδ hp (invariant_rational h ht ht' hu hc hm he).1 hb

end Septic.Motions
