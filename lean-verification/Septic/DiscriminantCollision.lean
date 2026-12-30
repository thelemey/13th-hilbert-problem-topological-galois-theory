import Septic.DiscriminantProduct
import Mathlib.LinearAlgebra.Vandermonde

/-! Записка 61, §5. Один многочлен от (1-t)⁻¹ на общем и особом слоях.
Общий слой и особый слой могут быть определены над разными полями. -/
namespace Septic.Motions
open Polynomial Finset
variable {k M A : Type} [Field k] [Field M] [Field A]
    [Algebra k M] [Algebra k A] [Algebra M A]
    {D : Derivation k M M} {d : Derivation k A A} {n : ℕ}

theorem pairProduct_det (y : Fin n → A) :
    pairProduct y = (Matrix.vandermonde y).det ^ 2 := by
  rw [Matrix.det_vandermonde,← prod_pow,pairProduct]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_pow]
  exact prod_congr rfl fun j _ => by ring

theorem stationary_collision [CharZero M] (h : ExtendsDerivation D d)
    {t : A} (ht : Transcendental M t) (hd : d t = 0)
    {y : Fin n → A} (hy : ∀ i, d (y i) = 0) (hi : Function.Injective y)
    {Δ : M[X]} (he : aeval (1-t)⁻¹ Δ = (Matrix.vandermonde y).det ^ 2)
    {B : Type} [Field B] [Algebra k B] [Algebra M B] {δ : Derivation k B B}
    (hδ : ExtendsDerivation D δ) {s : B} {w : Fin n → B}
    (hs : s ≠ 1 → aeval (1-s)⁻¹ Δ = (Matrix.vandermonde w).det ^ 2)
    (hw : ¬ Function.Injective w) : δ s = 0 := by
  by_cases hs' : s = 1
  · rw [hs',Derivation.map_one_eq_zero]
  have ht' : Transcendental M (1-t)⁻¹ := by
    intro ha
    apply ht
    simpa using (isAlgebraic_one (R := M) (A := A)).sub ha.inv
  have hc : d (1-t)⁻¹ = 0 := by
    rw [Derivation.leibniz_inv,map_sub,Derivation.map_one_eq_zero,hd,sub_zero,smul_zero]
  have hz : aeval (1-s)⁻¹ Δ = 0 := by
    rw [hs hs',← pairProduct_det]
    exact not_ne_iff.mp (fun hn => hw (pairProduct_ne.mp hn))
  rw [← pairProduct_det] at he
  have hh := stationary_zero h hc ht' (stationary_product hy) (pairProduct_ne.mpr hi)
    (isCoprime_one_right (x := Δ)) monic_one (by rw [map_one,mul_one,he]) hδ hz
  have hv : δ (1-((1-s)⁻¹)⁻¹) = 0 := by
    rw [map_sub,Derivation.map_one_eq_zero,Derivation.leibniz_inv,hh,smul_zero,sub_zero]
  simpa using hv

end Septic.Motions
