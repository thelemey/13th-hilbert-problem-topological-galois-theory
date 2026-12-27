import Septic.ResidueSigns

/-! Записка 44, §6. Две явные дробно-линейные карты. Из уравнения
квадратного корня убираем малый знаменатель до редукции. -/
namespace Septic
variable {M : Type} [Field M] {p q : M} {t w : Label → M}
    {V : ValuationSubring M} {u : Label → Resid V} {v : Resid V}

def branchChart (q : M) (t w : Label → M) (i : Label) : M :=
  q+(t i-q)*(w i+1)/2

theorem branch_chart [CharZero M] (hp : p-q ≠ 0) (hn : ∀ i, t i-q ≠ 0)
    (hw : ∀ i, w i^2 = moving p q (t i)) :
    ProjectivePair w (branchChart q t w) := by
  refine ⟨q,-(p+q)/2,1,-1,?_,fun i => ?_⟩
  · convert div_ne_zero hp (two_ne_zero : (2:M) ≠ 0) using 1
    ring
  · have hh := (eq_div_iff (hn i)).mp (hw i)
    unfold branchChart
    linear_combination hh/2

theorem chart_limit [CharZero (Resid V)] (s : Finset Label)
    (ht : ∀ i, Reduces V (t i) (u i)) (hq : Reduces V q v)
    (hw : ∀ i, Reduces V (w i) (if i ∈ s then 1 else -1)) (i : Label) :
    Reduces V (branchChart q t w i) (repeated s u v i) := by
  have hh := hq.add ((((ht i).sub hq).mul ((hw i).add (Reduces.one V))).div
    (Reduces.ofNat V 2) two_ne_zero)
  by_cases hi : i ∈ s
  · rw [if_pos hi,one_add_one_eq_two,mul_div_cancel_right₀ _ two_ne_zero,add_sub_cancel] at hh
    rwa [repeated,if_pos hi]
  · simpa [branchChart,repeated,hi] using hh

theorem minus_chart [CharZero M] (hp : p-q ≠ 0) (hn : ∀ i, t i-q ≠ 0)
    (hw : ∀ i, w i^2 = moving p q (t i)) :
    ProjectivePair w (branchChart q t (fun i => -w i)) := by
  have hg : ProjectivePair w (fun i => -w i) :=
    ⟨-1,0,0,1,by simp,fun i => by simp⟩
  exact hg.trans (branch_chart hp hn (fun i => (neg_sq _).trans (hw i)))

end Septic
