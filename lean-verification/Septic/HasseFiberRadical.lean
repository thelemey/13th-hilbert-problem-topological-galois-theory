import Septic.HasseFiberFrobenius

/-! Записка 55. §5. Радикал алгебры слоя и точное ядро линейной подстановки. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

open Polynomial Cycles
variable [CharP k 17] (t : Fin 18)

noncomputable def L (k : Type) [Field k] (t : Fin 18) : k[X] := ev X (repeatedFactor t.val)
noncomputable def reduced (k : Type) [Field k] (t : Fin 18) : k[X] :=
  L k t * ev X (simple t.val)

omit [CharP k 17] in
theorem L_branch (k : Type) [Field k] (ht : t.val = 11 ∨ t.val = 12) :
    ∃ a : k, L k t = X - C a := by
  rcases ht with ht|ht
  · exact ⟨-2,by simp [L,repeatedFactor,ht,ev,map_ofNat,add_comm]⟩
  exact ⟨-8,by simp [L,repeatedFactor,ht,ev,map_ofNat,add_comm]⟩

omit [CharP k 17] in
theorem L_simple (k : Type) [Field k] (ht : ¬ (t.val = 11 ∨ t.val = 12)) :
    L k t = 1 := by
  obtain ⟨ha,hb⟩ := not_or.mp ht
  simp [L,repeatedFactor,ha,hb,ev_one]

theorem reduced_sep (k : Type) [Field k] [CharP k 17] : (reduced k t).Separable := by
  obtain ⟨ha,hb⟩ := separation k t
  refine Separable.mul ?_ ha hb.symm
  change (L k t).Separable
  by_cases ht : t.val = 11 ∨ t.val = 12
  · obtain ⟨a,h⟩ := L_branch t k ht
    rw [h];exact separable_X_sub_C
  rw [L_simple t k ht];exact separable_one

theorem fiber_factor (k : Type) [Field k] [CharP k 17] :
    P k t = reduced k t * L k t := by
  rw [P,ev_fiber,factorization,reduced,L]
  ring

theorem reduced_square (k : Type) [Field k] [CharP k 17] :
    P k t ∣ reduced k t ^ 2 := by
  rw [fiber_factor,sq]
  exact mul_dvd_mul_left _ (dvd_mul_right _ _)

theorem nil_iff (p : k[X]) :
    IsNilpotent (AdjoinRoot.mk (P k t) p) ↔ reduced k t ∣ p := by
  constructor
  · rintro ⟨n,hn⟩
    have hh := congrArg (fun x => x * AdjoinRoot.mk (P k t) p) hn
    dsimp only at hh
    rw [zero_mul,← pow_succ,← map_pow,AdjoinRoot.mk_eq_zero] at hh
    apply ((reduced_sep t k).squarefree.dvd_pow_iff_dvd (Nat.succ_ne_zero n)).mp
    exact dvd_trans (by rw [fiber_factor];exact dvd_mul_right _ _) hh
  intro hp
  refine ⟨2,?_⟩
  rw [← map_pow,AdjoinRoot.mk_eq_zero]
  exact dvd_trans (reduced_square t k) (pow_dvd_pow_of_dvd hp 2)

theorem fiber_kernel (x : AdjoinRoot (P k t)) :
    (fiberFrob k t x = 0 ↔ IsNilpotent x) ∧ (IsNilpotent x ↔ x^2 = 0) := by
  have hs : IsNilpotent x → x^2 = 0 := by
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      rw [nil_iff,← map_pow,AdjoinRoot.mk_eq_zero]
      exact fun hp => dvd_trans (reduced_square t k) (pow_dvd_pow_of_dvd hp 2)
  rw [kills_iff]
  exact ⟨⟨fun h => ⟨17,h⟩,fun h => by rw [show 17 = 2+15 by rfl,pow_add,hs h,zero_mul]⟩,
    hs,fun h => ⟨2,h⟩⟩


end Wedges

end Septic.HasseWitt
