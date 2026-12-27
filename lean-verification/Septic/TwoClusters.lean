import Septic.BranchChart

/-! Записка 44, §6. При трёх плюсах и четырёх минусах ни в одной
из двух карт предел не гамильтонов. Вместе они различают все метки. -/
namespace Septic
variable {M : Type} [Field M] {p q : M} {x t w : Label → M}
    {V : ValuationSubring M} {u : Label → Resid V} {v : Resid V}

def threeLabels : Finset Label := {0,1,2}

theorem MovingLimit.separate (hu : MovingLimit t p) (s : Finset Label)
    (i j : Label) (h : repeated s t p i = repeated s t p j)
    (h' : repeated sᶜ t p i = repeated sᶜ t p j) : i = j := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [repeated,hi,hj] at h h'
  · exact hu.1 h
  · exact (hu.2.1 i h).elim
  · exact (hu.2.1 j h.symm).elim
  · exact hu.1 h'

theorem clusters_excluded [CharZero M] [CharZero (Resid V)] (hu : MovingLimit u v)
    (ht : ∀ i, Reduces V (t i) (u i)) (hq : Reduces V q v)
    (hw : ∀ i, Reduces V (w i) (if i ∈ threeLabels then 1 else -1))
    (hpq : p-q ≠ 0) (hn : ∀ i, t i-q ≠ 0)
    (he : ∀ i, w i^2 = moving p q (t i)) (hx : Hamilton x) (hi : ∃ i, x i ≠ 0)
    (hg : ProjectivePair x w) : False := by
  have hw' (i) : Reduces V (-w i) (if i ∈ threeLabelsᶜ then 1 else -1) := by
    by_cases h : i ∈ threeLabels <;> simpa [h] using (hw i).neg
  have h₁ := (hg.trans (branch_chart hpq hn he)).symm
  have h₂ := (hg.trans (minus_chart hpq hn he)).symm
  have hh := reduce_two_charts hx hi h₁ h₂ (chart_limit _ ht hq hw)
    (chart_limit _ ht hq hw') (hu.separate _)
  exact hh.elim (hu.2.2 _ (by decide) (by decide)) (hu.2.2 _ (by decide) (by decide))

end Septic
