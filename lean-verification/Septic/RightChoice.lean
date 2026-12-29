import Septic.SquareAxes
import Septic.ReflectDescent
import Septic.TargetGenus

/-! Записка 50. Единственность параметра d при фиксированной левой координате. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter

structure RightChoice (k : Type) [Field k] [Algebra k M] (z t : Label → M) (d r : M) : Prop where
  scale : r ≠ 0
  regular : d ≠ 1
  rank : crossRank k t = 1
  free : FreeCross k t
  values : ∀ i, (1-d*z i)*squared t i = r*(1-z i)

theorem RightChoice.pair (h : RightChoice k z t d r) : ProjectivePair z (squared t) := by
  refine ⟨-r,r,-d,1,?_,fun i => ?_⟩
  · convert mul_ne_zero h.scale (sub_ne_zero.mpr h.regular) using 1
    ring
  linear_combination h.values i

theorem RightChoice.arrow (h : RightChoice k z t d r) : QuadMap t z :=
  (QuadMap.square t).post h.pair.symm

theorem RightChoice.inj (h : RightChoice k z t d r) (hz : Function.Injective z) :
    Function.Injective t := fun _ _ he => h.pair.injective hz (congrArg (fun x => x^2) he)

theorem RightChoice.map {N : Type} [Field N] [Algebra k N]
    (h : RightChoice k z t d r) (j : M →ₐ[k] N) :
    RightChoice k (j ∘ z) (j ∘ t) (j d) (j r) := by
  refine ⟨(map_ne_zero_iff j j.injective).mpr h.scale,?_,(crossRank_map j t).trans h.rank,
    cross_transfer j h.free,fun i => ?_⟩
  · rw [← map_one j]
    exact j.injective.ne h.regular
  simpa only [squared,map_mul,map_sub,map_one,map_pow] using congrArg j (h.values i)

theorem RightChoice.unique_closed [CharZero k] [CharZero M] [IsAlgClosed M]
    (h : RightChoice k z t d r) (g : RightChoice k z u e v)
    (hi : Function.Injective z) (hr : 3 ≤ crossRank k z) : d = e := by
  have hp := unique_source (h.inj hi) (g.inj hi) hi h.arrow g.arrow h.rank g.rank hr h.free
  obtain ⟨a,b,c,f,hd,hf⟩ := hp
  have hg : GraphEq (squared t) (squared u) (v*(1-d)) 0 (e-d) (r*(1-e)) := by
    intro i
    linear_combination (r-d*squared t i)*g.values i - (v-e*squared u i)*h.values i
  have ha := mul_ne_zero g.scale (sub_ne_zero.mpr h.regular.symm)
  have he := mul_ne_zero h.scale (sub_ne_zero.mpr g.regular.symm)
  have hn : v*(1-d)*(r*(1-e))-0*(e-d) ≠ 0 := by simpa using mul_ne_zero ha he
  rcases square_axes (h.inj hi) hd hf hn hg with h'|h'
  · exact (sub_eq_zero.mp h'.2.2.2).symm
  exact (ha h'.2.2.1).elim

theorem RightChoice.unique [CharZero k] [CharZero M]
    (h : RightChoice k z t d r) (g : RightChoice k z u e v)
    (hi : Function.Injective z) (hr : 3 ≤ crossRank k z) : d = e := by
  let j := IsScalarTower.toAlgHom k M (AlgebraicClosure M)
  exact j.injective ((h.map j).unique_closed (g.map j) (j.injective.comp hi)
    (hr.trans_eq (crossRank_map j z).symm))

end Septic.Descent
