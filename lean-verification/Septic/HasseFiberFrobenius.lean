import Septic.HasseCycleFibers
import Mathlib.RingTheory.AdjoinRoot

/-! Записка 55. §5. Линейная подстановка X ↦ X¹⁷ на алгебре произвольного рационального слоя, включая бесконечность. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

open Polynomial Cycles
variable [CharP k 17] (t : Fin 18)

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

noncomputable def P (k : Type) [Field k] (t : Fin 18) : k[X] := ev X (fiber t.val)

omit [CharP k 17] in
theorem P_monic (k : Type) [Field k] (t : Fin 18) : (P k t).Monic := by
  rw [P,ev_fiber]
  split
  · exact (monic_X.pow 7).add_of_left (degree_lt_degree (by simp))
  exact monic_septic _ _ _

theorem fixed_coeffs (k : Type) [Field k] [CharP k 17] (t : Fin 18) :
    (P k t).map (frobenius k 17) = P k t := by
  change mapRingHom (frobenius k 17) (ev X (fiber t.val)) = _
  rw [ev_map,show mapRingHom (frobenius k 17) X = X from map_X (frobenius k 17)]
  rfl

theorem expand_criterion (p : k[X]) :
    P k t ∣ expand k 17 p ↔ P k t ∣ p^17 := by
  rw [← Polynomial.map_dvd_map (frobenius k 17) (frobenius k 17).injective (P_monic k t),
    fixed_coeffs,expand_char]

omit [CharP k 17] in
theorem substitute (p : k[X]) :
    aeval (AdjoinRoot.root (P k t)^17) p = AdjoinRoot.mk (P k t) (expand k 17 p) := by
  rw [← AdjoinRoot.aeval_eq,expand_eq_comp_X_pow,aeval_comp, map_pow,aeval_X]

noncomputable def fiberFrob (k : Type) [Field k] [CharP k 17] (t : Fin 18) :
    AdjoinRoot (P k t) →ₐ[k] AdjoinRoot (P k t) :=
  AdjoinRoot.liftHom _ (AdjoinRoot.root (P k t)^17) (by
    rw [substitute,AdjoinRoot.mk_eq_zero,expand_criterion]
    exact dvd_pow_self _ (by decide))

theorem kills_iff (x : AdjoinRoot (P k t)) : fiberFrob k t x = 0 ↔ x^17 = 0 := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [fiberFrob,AdjoinRoot.liftHom_mk,substitute,AdjoinRoot.mk_eq_zero,expand_criterion,
      ← map_pow,AdjoinRoot.mk_eq_zero]


end Wedges

end Septic.HasseWitt
