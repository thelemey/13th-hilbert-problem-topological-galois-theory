import Septic.SignDistribution

/-! Записка 46, §7. Формула (3) и новые границы рода в отсутствие
отмеченных точек. -/
namespace Septic
open Finset
variable {ι : Type} {Z : Finset ι} {d : ι → SignProfile} {m ε W : ι → ℤ}
    {h : ℤ} {g : ℕ} {a : ℕ → ℤ}

namespace SignBalance
variable (b : SignBalance Z d m ε W h g) (ho : ∀ i ∈ Z, (d i).mark = none)
    (u : UniformSigns Z d m a)
include b ho u

theorem distribution : 2*h = a 0 + 7*a 1 + 21*a 2 + 35*a 3 ∧
    35*h = 70*a 0 + 280*a 1 + 420*a 2 + 350*a 3 ∧ 3*h ≤ 4*(g:ℤ)-4 := by
  have he (i) (hi : i ∈ Z) : ε i = 0 ∧ W i = m i * (2*monoCount (d i).A.card) := by
    rcases (b.weights i hi).2.2.2 with ⟨_,he,hw⟩|⟨hn,_⟩
    · exact ⟨he,by rw [hw]; ring⟩
    exact (hn (ho i hi)).elim
  have h₀ : monoCount 0 = 35 := by decide
  have h₁ : monoCount 1 = 20 := by decide
  have h₂ : monoCount 2 = 10 := by decide
  have h₃ : monoCount 3 = 5 := by decide
  refine ⟨?_,?_,?_⟩
  · simpa only [mul_one,b.diagonal] using u.weighted (fun _ => 1)
  · rw [← b.sections,sum_congr rfl fun i hi => (he i hi).2,u.weighted (fun n => 2*monoCount n),
      h₀,h₁,h₂,h₃]
    ring
  · have hh := b.ramification
    rw [sum_eq_zero (fun i hi => (he i hi).1),sub_zero] at hh
    exact hh

theorem distribution_formula :
    a 0 + 3*a 1 + a 2 = 5*a 3 ∧ h = 20*a 3 + 2*a 1 + 10*a 2 ∧ 1 ≤ a 3 := by
  obtain ⟨h₁,h₂,_⟩ := b.distribution ho u
  have he (i) (hi : i ∈ Z) := (b.weights i hi).1.le
  have ha := u.nonneg he (n := 0) (by decide)
  have hb := u.nonneg he (n := 1) (by decide)
  have hc := u.nonneg he (n := 2) (by decide)
  have hh := b.positive
  omega

theorem ordinary_bounds :
    20 ≤ h ∧ 16 ≤ g ∧ (a 0 = 0 → 42 ≤ h ∧ 33 ≤ g) := by
  obtain ⟨h₁,h₂,h₃⟩ := b.distribution_formula ho u
  have he (i) (hi : i ∈ Z) := (b.weights i hi).1.le
  have hb := u.nonneg he (n := 1) (by decide)
  have hc := u.nonneg he (n := 2) (by decide)
  have hh := (b.distribution ho u).2.2
  by_cases ha : a 3 = 1 <;> omega

omit u in
theorem unmarked_bounds (o : WeightedOrbits Z d m) :
    20 ≤ h ∧ 16 ≤ g ∧ ((∀ i ∈ Z, (d i).A ≠ ∅) → 42 ≤ h ∧ 33 ≤ g) := by
  obtain ⟨a,ha⟩ := o.uniform (fun i hi => (b.weights i hi).1.le)
  obtain ⟨h₁,h₂,h₃⟩ := b.ordinary_bounds ho ha
  refine ⟨h₁,h₂,fun hne => h₃ ?_⟩
  have he := ha ∅ (by simp)
  have hh : (Z.filter fun i => (d i).A = ∅) = ∅ := by
    ext i
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun h => hne i h.1 h.2
  rwa [hh,sum_empty,card_empty,eq_comm] at he

end SignBalance
end Septic
