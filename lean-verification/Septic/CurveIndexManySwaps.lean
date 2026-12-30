import Septic.CurveIndexHookDichotomy
import Septic.CurveIndexEighteen
import Septic.PriceJMAlternating

/-! Записка 04. §6. Дихотомия в размерностях до тринадцати без списка характеров. -/
namespace Septic.CurveIndex
open Module Module.End Finset Equiv Price Price.JM
open scoped Classical
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {s : ℕ → Module.End k V} {n i j : ℕ}
    {p : List ℤ} {L : List (List ℤ)}

open Equiv.Perm
abbrev Alt (n : ℕ) := alternatingGroup (Fin n)

noncomputable def evenConj (a : ℤˣ) : Alt 7 →* Alt 7 where
  toFun g := factor a g.val
  map_one' := by rw [Subgroup.coe_one,factor_one]
  map_mul' := by
    intro g f
    rw [Subgroup.coe_mul,factor_mul,mem_alternatingGroup.mp g.property,mul_one]

theorem evenConj_inj (a : ℤˣ) : Function.Injective (evenConj a) := by
  intro g h he
  have hh := congrArg Subtype.val he
  change liftSign a * g.val * (liftSign (a * sign g.val))⁻¹ =
    liftSign a * h.val * (liftSign (a * sign h.val))⁻¹ at hh
  rw [mem_alternatingGroup.mp g.property,mem_alternatingGroup.mp h.property] at hh
  exact Subtype.ext (mul_left_cancel (mul_right_cancel hh))

def crossed (p : PairIndex) : Alt 7 :=
  ⟨crossSwap p,mem_alternatingGroup.mpr (word_even p)⟩

theorem crossed_inj : Function.Injective crossed :=
  fun _ _ he => cross_swap_distinct (congrArg Subtype.val he)

theorem nonzero_at {x : ℤˣ → V} (hx : x ≠ 0) : ∃ a : ℤˣ, x a ≠ 0 := by
  by_contra! h
  exact hx (funext h)

theorem many_swaps [CharZero k] [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]
    (ρ : Alt 7 →* Module.End k V) (hd : finrank k V ≤ 13) :
    (∃ (ι : Alt 6 →* Alt 7) (v : V), Function.Injective ι ∧ v ≠ 0 ∧
      ∀ g, ρ (ι g) v = v ∨ ρ (ι g) v = -v) ∨
    (∃ (u : PairIndex → Alt 7) (v : V), Function.Injective u ∧ v ≠ 0 ∧
      ∀ p, orderOf (u p) = 2 ∧ ρ (u p) v = -v) := by
  have hr : Reflects (fun i => induce ρ (adj i)) 7 :=
    reflects_of_odd parity parity_inj (fun _ hi => induce_odd ρ (by omega))
  rcases dichotomy (induce ρ) (by rw [rank_induce];omega) hr with
    ⟨x,hx,he⟩ | ⟨x,hx,hl,hr'⟩
  · obtain ⟨a,ha⟩ := nonzero_at hx
    refine Or.inl ⟨onSix a,x a,onSix_inj a,ha,fun g => ?_⟩
    have hh : induce ρ (JM.stabilizer g.val) x a = ρ (onSix a g) (x a) := by
      change ρ (onSix a g) (x (a*sign (JM.stabilizer g.val))) = _
      rw [sign_stabilizer,mul_one]
    rw [← hh]
    exact (he g.val).imp (fun h => congrFun h a) (fun h => congrFun h a)
  obtain ⟨a,ha⟩ := nonzero_at hx
  refine Or.inr ⟨evenConj a ∘ crossed,x a,(evenConj_inj a).comp crossed_inj,ha,fun p => ⟨?_,?_⟩⟩
  · rw [Function.comp_apply,orderOf_injective _ (evenConj_inj a),← Subgroup.orderOf_coe]
    exact cross_swap_order _
  have hh := congrFun (cross_swap_action (induce ρ) hl hr' p) a
  change ρ (evenConj a (crossed p)) (x (a*sign (crossSwap p))) = -x a at hh
  rwa [word_even,mul_one] at hh

end Septic.CurveIndex
