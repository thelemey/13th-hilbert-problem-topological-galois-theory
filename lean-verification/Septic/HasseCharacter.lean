import Septic.HassePairCharacter
import Septic.HasseHodge

/-! Записка 55. §5. Целочисленные формулы вычисляют следы перестановок на внешних степенях над полем характеристики 17. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

variable [CharP k 17]

theorem triangles_single (k : Type) [Field k] [CharP k 17] (p : Pair) :
    (triangles k).symm (Pi.single p 1) = star k p :=
  (triangles k).symm_apply_eq.mpr (restrict_star k p).symm

theorem diag_pull (k : Type) [Field k] [CharP k 17] (g : Perm Label) (p : Pair) :
    (triangles k).conj (pull k g) (Pi.single p 1) p =
      (diagMinor g p.val.1 p.val.2 : k) := by
  simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,triangles_single]
  change (star k p).val (g p.val.1.succ) (g p.val.2.succ) = _
  simp [star,diagMinor,rep,diff,edge,apply_ite Int.cast]

theorem trace_pull (k : Type) [Field k] [CharP k 17] (g : Perm Label) :
    LinearMap.trace k _ (pull k g) = (Cycles.pairCharacter g : k) := by
  rw [← LinearMap.trace_conj' _ (triangles k),
    LinearMap.trace_eq_matrix_trace k (Pi.basisFun k Pair),pair_formula,pairSum]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,
    Pi.basisFun_apply,diag_pull,Int.cast_sum]

theorem character (k : Type) [Field k] [CharP k 17] (g : Perm Label) (four : Bool) :
    LinearMap.trace k _ (act k four g) = (Cycles.exteriorValue g four : k) := by
  rw [trace_act,trace_pull]
  cases four <;> simp [characterSign,Cycles.exteriorValue]

theorem trace_by_permutations (k : Type) [Field k] [CharP k 17] [IsAlgClosed k] :
    ∃ (x : Fin 18 → Bool → Label → k) (σ : Fin 18 → Bool → Perm Label),
      (∀ t b, Cycles.FiberAction t (x t b) (σ t b)) ∧
      (∀ t, t.val = 11 ∨ t.val = 12 → Perm.sign (σ t false) ≠ Perm.sign (σ t true)) ∧
      ∀ four, (HW k four).trace = -∑ t, (LinearMap.trace k _ (act k four (σ t false)) +
        LinearMap.trace k _ (act k four (σ t true))) / 2 := by
  obtain ⟨x,σ,hx,_,hs,hm,ht⟩ := Cycles.frobenius_trace k
  refine ⟨x,σ,hx,hs,fun four => ?_⟩
  rw [ht]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [character,character,eq_div_iff (two_ne k),mul_comm]
  simpa only [Int.cast_mul,Int.cast_add,Int.cast_ofNat] using
    congrArg (Int.cast (R:=k)) (hm t four)


end Wedges

end Septic.HasseWitt
