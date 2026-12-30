import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-! Записка 58. §2. Максимальный по мономиальному порядку член среди коэффициентов максимального нормирования. -/
namespace Septic.Price
open MvPolynomial Finset
open scoped Classical
variable {K Γ ι : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {p q : MvPolynomial ι K} {v : Valuation K Γ} {m : MonomialOrder ι}
    {a b : ι →₀ ℕ}

structure Peak (v : Valuation K Γ) (m : MonomialOrder ι) (p : MvPolynomial ι K)
    (a : ι →₀ ℕ) : Prop where
  nz : v (coeff a p) ≠ 0
  bound : ∀ i, v (coeff i p) ≤ v (coeff a p)
  last : ∀ i, v (coeff i p) = v (coeff a p) → m.toSyn i ≤ m.toSyn a

theorem peak_exists (v : Valuation K Γ) (m : MonomialOrder ι) (hp : p ≠ 0) :
    ∃ a, Peak v m p a := by
  have hn := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hp)
  obtain ⟨i,hi,hu⟩ := p.support.exists_max_image (fun j => v (coeff j p)) hn
  let T := p.support.filter fun j => v (coeff j p) = v (coeff i p)
  obtain ⟨a,ha,hl⟩ := T.exists_max_image m.toSyn ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨hm,he⟩ := mem_filter.mp ha
  have h₀ := v.ne_zero_iff.mpr (mem_support_iff.mp hm)
  refine ⟨a,h₀,fun j => ?_,fun j hj => ?_⟩
  · rw [he]
    by_cases h : j ∈ p.support
    · exact hu j h
    rw [(not_ne_iff.mp (mt mem_support_iff.mpr h)),map_zero]
    exact zero_le' _
  exact hl j (mem_filter.mpr ⟨mem_support_iff.mpr (v.ne_zero_iff.mp (hj.trans_ne h₀)),hj.trans he⟩)

theorem Peak.unique_pair (hp : Peak v m p a) (hq : Peak v m q b)
    {c d : ι →₀ ℕ} (he : c+d = a+b)
    (hc : v (coeff c p) = v (coeff a p)) (hd : v (coeff d q) = v (coeff b q)) :
    (c,d) = (a,b) := by
  have h : c = a := by
    apply m.toSyn.injective
    apply le_antisymm (hp.last c hc)
    apply le_of_add_le_add_right (a := m.toSyn b)
    rw [← map_add,← he,map_add]
    exact add_le_add (le_refl _) (hq.last d hd)
  subst c
  have he' := add_left_cancel he
  rw [he']

end Septic.Price
