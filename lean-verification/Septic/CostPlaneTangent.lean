import Septic.CostPlaneExists

/-! Записка 60. §4. Тривиальность касательного пространства сечения в каждой точке. -/
namespace Septic.Cost
open Finset
open scoped Classical
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {A : Fin n × Fin (m+1) → M} {s t : Fin (m+1) → M}
variable {V : ValuationSubring M} {w z : Fin (m+1) → Resid V}

def PlaneTangent (A : Fin n × Fin (m+1) → M) (t s : Fin (m+1) → M) : Prop :=
  s 0 = 0 ∧ ∀ j : Fin m, ∑ i, plane A s i * plane A t i ^ j.val = 0

theorem special_tangent [CharZero M] (h : PlaneSol (specialPlane M e) t) (hr : 0 < r)
    (hd : PlaneTangent (specialPlane M e) t s) : s = 0 := by
  have hz : (fun i : Fin m => s i.succ) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (h.special.injective hr)
    intro j
    have he := hd.2 j
    simp only [special_plane] at he
    rw [pivot_sum e (fun l => s l * t l ^ j.val),hd.1,zero_mul,mul_zero,add_zero] at he
    exact he
  funext i
  cases i using Fin.cases with
  | zero => exact hd.1
  | succ a => exact congrFun hz a

theorem plane_tangent [CharZero (Resid V)]
    (hA : ∀ p, Reduces V (A p) (specialPlane (Resid V) e p)) (hr : 0 < r)
    (h : PlaneSol A t) (hd : PlaneTangent A t s) : s = 0 := by
  by_contra hn
  obtain ⟨w,hw,ht⟩ := h.reduce hA
  obtain ⟨c,b,_,hb,i,hi⟩ := integral_coordinates V s
    (show ∃ i, s i ≠ 0 by simpa [funext_iff] using hn)
  have hc : b = 0 := by
    apply special_tangent hw hr
    constructor
    · have h₀ := hb 0
      rw [hd.1,mul_zero] at h₀
      exact h₀.unique (Reduces.zero V)
    intro j
    have he := Reduces.sum univ fun i =>
      (plane_reduce hA hb i).mul ((plane_reduce hA ht i).pow j.val)
    simp only [plane_scale,mul_assoc,← mul_sum,hd.2 j,mul_zero] at he
    exact he.unique (Reduces.zero V)
  exact hi (congrFun hc i)

end Septic.Cost
