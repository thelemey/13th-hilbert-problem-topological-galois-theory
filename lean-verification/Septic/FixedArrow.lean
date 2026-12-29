import Septic.FrameDistance
import Septic.FiniteFrame

/-! Записка 51. Дробно-линейная замена с коэффициентами в заданном подполе. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
open IntermediateField
variable {k : Type} [Field k] [Algebra k M] {D : IntermediateField k M}
    {u : Label → M}

structure Arrow (D : IntermediateField k M) (x y : Label → M) where
  a : M
  b : M
  c : M
  d : M
  ha : a ∈ D
  hb : b ∈ D
  hc : c ∈ D
  hd : d ∈ D
  det : a*d-b*c ≠ 0
  rel : GraphEq x y a b c d

namespace Arrow
variable (B : Arrow D x y) (hv : ∀ a ∈ D, a ∈ v.valuationSubring)
include B

theorem pair : ProjectivePair x y := ⟨_,_,_,_,B.det,B.rel⟩

def den (i : Label) := B.c*x i+B.d

include hv

theorem good : Good v B.a B.b B.c B.d :=
  ⟨hv _ B.ha,hv _ B.hb,hv _ B.hc,hv _ B.hd,
    constant_unit hv (D.sub_mem (D.mul_mem B.ha B.hd) (D.mul_mem B.hb B.hc)) B.det⟩

theorem distance (hx : Function.Injective x) (hij : i ≠ j) :
    contact v y i j = contact v x i j :=
  (B.good hv).distance (B.rel i) (B.rel j) (hx.ne hij)

theorem large (hi : 1 < v (x i)) :
    y i ≠ 0 ∧ (placeOrder v (y i) = 0 ∨ |placeOrder v (y i)| = poleOrder v (x i)) := by
  have hn : y i ≠ 0 := by
    intro hy
    have hh := B.rel i
    rw [hy,mul_zero] at hh
    by_cases hz : B.a = 0
    · rw [hz,zero_mul,zero_add] at hh
      exact B.det (by rw [hz,← hh,zero_mul,zero_mul,sub_zero])
    have he := eq_neg_of_add_eq_zero_left hh.symm
    have ht := congrArg v he
    rw [map_mul,constant_unit hv B.ha hz,one_mul,v.map_neg] at ht
    exact hi.not_ge (ht.le.trans (hv _ B.hb))
  exact ⟨hn,(B.good hv).large (B.rel i) (constant_unit hv B.ha) (constant_unit hv B.hb)
    (constant_unit hv B.hc) (constant_unit hv B.hd) hi hn⟩

end Arrow

end Septic.Parameters
