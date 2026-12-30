import Septic.MotionsExtend

/-! Записка 61. §7. Явное исключение члена шестой степени над полем текущего этапа. -/
namespace Septic.Motions
open Polynomial IntermediateField
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {y : Label → M}
    {D : IntermediateField k M}
variable {E : Type} [Field E] [Algebra E M] {x : Label → M} {U g : E[X]}

noncomputable def labels (x : Label → M) (P : E[X]) (i : Label) := aeval (x i) P

theorem eliminate_six (hm : g.Monic) (hg : g.natDegree = 7) (hx : ∀ i, aeval (x i) g = 0)
    (hu : U.natDegree = 6) :
    ∃ (P : E[X]) (p : E), P.natDegree ≤ 5 ∧
      labels x P = fun i => (labels x U i)^2 - algebraMap E M p * labels x U i := by
  let V := (U^2) %ₘ g
  let p := V.coeff 6 / U.coeff 6
  have hn : g ≠ 1 := by intro h;rw [h,natDegree_one] at hg;omega
  have hv : V.natDegree < 7 := (natDegree_modByMonic_lt _ hm hn).trans_eq hg
  have hc : U.coeff 6 ≠ 0 := by
    rw [← hu,coeff_natDegree,leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (show 0 < U.natDegree by omega)
  refine ⟨V-C p * U,p,?_,?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro l hl
    rw [coeff_sub,coeff_C_mul]
    by_cases h : l = 6
    · rw [h,show p = V.coeff 6 / U.coeff 6 from rfl,div_mul_cancel₀ _ hc,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (p:=V) (by omega),
      coeff_eq_zero_of_natDegree_lt (p:=U) (by omega),mul_zero,sub_zero]
  funext i
  simp only [labels,map_sub,map_mul,aeval_C,V,aeval_modByMonic_eq_self_of_root hm (hx i),map_pow]

theorem reduce_six (hm : g.Monic) (hg : g.natDegree = 7) (hx : ∀ i, aeval (x i) g = 0)
    (hd : Algebra.trdeg k D = 1) (hy : ∀ i, labels x U i ∈ D)
    (hi : Function.Injective (labels x U)) (hp : 0 < U.natDegree) (hl : U.natDegree < 7) :
    ∃ P : E[X], 0 < P.natDegree ∧ P.natDegree ≤ 5 ∧ rank k (labels x P) ≤ 2 := by
  by_cases hu : U.natDegree = 6
  · obtain ⟨P,p,hP,he⟩ := eliminate_six hm hg hx hu
    refine ⟨P,?_,hP,he.symm ▸ quadratic_rank hd hy (algebraMap E M p)⟩
    by_contra! h
    obtain ⟨i,j,hij⟩ := quadratic_nonconstant hi (algebraMap E M p)
    apply hij
    change (fun l => (labels x U l)^2 - algebraMap E M p * labels x U l) i =
      (fun l => (labels x U l)^2 - algebraMap E M p * labels x U l) j
    rw [← he,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),labels,labels,aeval_C,aeval_C]
  exact ⟨U,hp,by omega,in_field (by rw [hd];norm_num) hy⟩

end Septic.Motions
