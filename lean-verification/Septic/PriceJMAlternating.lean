import Septic.PriceJMInduce
import Septic.PriceJMSymmetric

/-! Записка 58. §8. Прямая для подгруппы A₆ в любой ненулевой размерности до девяти. -/
namespace Septic.Price
open Module Module.End Finset Equiv
open scoped Classical
namespace JM
variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
    {T : Module.End k V} {v w : V} {a : k}
open Equiv.Perm
variable (ρ : alternatingGroup (Fin 7) →* Module.End k V)

theorem sign_stabilizer (g : alternatingGroup (Fin 6)) : sign (stabilizer g.val) = 1 :=
  (stabilizer_sign _).trans (mem_alternatingGroup.mp g.property)

noncomputable def onSix (a : ℤˣ) : alternatingGroup (Fin 6) →* alternatingGroup (Fin 7) where
  toFun g := factor a (stabilizer g.val)
  map_one' := by rw [Subgroup.coe_one,map_one,factor_one]
  map_mul' := by
    intro g f
    rw [Subgroup.coe_mul,map_mul,factor_mul,sign_stabilizer,mul_one]

theorem onSix_inj (a : ℤˣ) : Function.Injective (onSix a) := by
  intro g h he
  have hh := congrArg Subtype.val he
  change liftSign a * stabilizer g.val * (liftSign (a * sign (stabilizer g.val)))⁻¹ =
    liftSign a * stabilizer h.val * (liftSign (a * sign (stabilizer h.val)))⁻¹ at hh
  rw [sign_stabilizer,sign_stabilizer] at hh
  exact Subtype.ext (stabilizer_inj (mul_left_cancel (mul_right_cancel hh)))

theorem alternating_line [CharZero k] [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (hd : finrank k V < 10) :
    ∃ (ι : alternatingGroup (Fin 6) →* alternatingGroup (Fin 7)) (v : V),
      Function.Injective ι ∧ v ≠ 0 ∧ ∀ g, ρ (ι g) v = v ∨ ρ (ι g) v = -v := by
  have hr : Reflects (fun i => induce ρ (adj i)) 7 :=
    reflects_of_odd parity parity_inj (fun _ hi => induce_odd ρ (by omega))
  obtain ⟨x,hx,he⟩ := line_on_six (induce ρ) (Or.inr ⟨by rw [rank_induce];omega,hr⟩)
  obtain ⟨a,ha⟩ : ∃ a : ℤˣ, x a ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  refine ⟨onSix a,x a,onSix_inj a,ha,fun g => ?_⟩
  have hh : induce ρ (stabilizer g.val) x a = ρ (onSix a g) (x a) := by
    change ρ (onSix a g) (x (a*sign (stabilizer g.val))) = _
    rw [sign_stabilizer,mul_one]
  rw [← hh]
  exact (he g.val).imp (fun h => congrFun h a) (fun h => congrFun h a)

end JM

end Septic.Price
