import Septic.CurveIndexArcRootFix
import Septic.CurveIndexArcCycleData

/-! Записка 04. §2, лемма 3. Согласованный выбор нормирующего корня для тройного слияния. -/
namespace Septic.CurveIndex
open Finset
open scoped Classical
variable {k F : Type} [Field k] [Field F] [Algebra k F] {β : F ≃ₐ[k] F} {a : Fin 3 → F}
    {b u v : F} {n : ℕ}

theorem power_seven_fixed (h : β u = u) : (β^7) u = u := by
  suffices ∀ n : ℕ, (β^n) u = u from this 7
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ' β,AlgEquiv.mul_apply,ih,h]

theorem cyclic_norm [IsAlgClosed k] [IsAlgClosed F] (ha : ResidualTriple v a)
    (hc : ∀ i, β (a i) = a (tailCycle i)) (hv : β v = v) (hn : v ≠ 0) :
    ∃ b : F, b^7 = -(v * ∏ i, a i) ∧ b ≠ 0 ∧ (β^7) b = b := by
  have hh (i : Fin 3) : a i ≠ 0 := by
    intro h
    have he : tailCycle i = i := ha.inj (by rw [← hc,h,map_zero])
    fin_cases i <;> contradiction
  have hp := prod_ne_zero_iff.mpr (fun i (_ : i ∈ (univ : Finset (Fin 3))) => hh i)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (-(v * ∏ i, a i)) (by decide : 0 < 7)
  have hu : b ≠ 0 := by
    intro h
    exact neg_ne_zero.mpr (mul_ne_zero hn hp) (hb.symm.trans (by rw [h,zero_pow (by decide)]))
  refine ⟨b,hb,hu,fixes_radical (by decide) hu ?_⟩
  rw [hb,map_neg,map_mul,hv,map_prod]
  simp only [hc,Equiv.prod_comp tailCycle a]

end Septic.CurveIndex
