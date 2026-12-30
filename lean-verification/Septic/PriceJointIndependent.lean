import Septic.PriceMovingEigen

/-! Записка 58. §7. Независимость векторов с попарно различными парами собственных значений. -/
namespace Septic.Price
open Module Module.End Finset
open scoped Classical
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

theorem separate_vectors {ι : Type} [Fintype ι] {v : ι → V}
    (hn : ∀ i, v i ≠ 0)
    (hs : ∀ i j, i ≠ j → ∃ (T : Module.End k V) (u : ι → k),
      (∀ a, T (v a) = u a • v a) ∧ u i ≠ u j) :
    LinearIndependent k v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hh (S : Finset ι) (hS : i ∉ S) (d : ι → k)
      (hd : d i • v i + ∑ a ∈ S, d a • v a = 0) : d i = 0 := by
    induction S using Finset.induction_on generalizing d with
    | empty =>
      rw [sum_empty,add_zero] at hd
      exact (smul_eq_zero.mp hd).resolve_right (hn i)
    | @insert j S hj ih =>
      rw [mem_insert,not_or] at hS
      obtain ⟨T,u,hu,he⟩ := hs i j hS.1
      let F := T - u j • (1 : Module.End k V)
      have hF (a) : F (d a • v a) = (d a * (u a-u j)) • v a := by
        rw [map_smul]
        change d a • (T (v a) - u j • v a) = _
        rw [hu,← sub_smul,mul_smul]
      have ht := congrArg F hd
      rw [sum_insert hj,map_add,map_add,map_sum,map_zero,hF,hF,sub_self,mul_zero,
        zero_smul,zero_add,sum_congr rfl (fun a (_ : a ∈ S) => hF a)] at ht
      exact (mul_eq_zero.mp (ih hS.2 (fun a => d a * (u a-u j)) ht)).resolve_right
        (sub_ne_zero.mpr he)
  exact hh (univ.erase i) (notMem_erase i _) c
    ((add_sum_erase _ (fun j => c j • v j) (mem_univ i)).trans hc)

theorem joint_li {ι : Type} [Fintype ι] {v : ι → V}
    {u w : ι → k} {A B : Module.End k V}
    (ha : ∀ i, A.HasEigenvector (u i) (v i))
    (hb : ∀ i, B.HasEigenvector (w i) (v i))
    (hi : Function.Injective fun i => (u i,w i)) :
    LinearIndependent k v := by
  apply separate_vectors (k:=k) (fun i => (ha i).2)
  intro i j h
  by_cases hu : u i = u j
  · exact ⟨B,w,fun a => (hb a).apply_eq_smul,fun he => h (hi (Prod.ext hu he))⟩
  exact ⟨A,u,fun a => (ha a).apply_eq_smul,hu⟩

end Septic.Price
