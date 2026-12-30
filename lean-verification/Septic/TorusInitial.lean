import Septic.TorusValues

/-! Записка 57. §2. Старший член при нормировании с попарно различными значениями мономов. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}
variable {V : ValuationSubring Ω} {x : Fin n → Ω}

open MvPolynomial

def ConstantUnits (k : Type) [Field k] [Algebra k Ω] (V : ValuationSubring Ω) : Prop :=
  ∀ c : k, c ≠ 0 → V.valuation (algebraMap k Ω c) = 1

noncomputable def term (x : Fin n → Ω) (P : MvPolynomial (Fin n) k) (a : Fin n →₀ ℕ) :=
  algebraMap k Ω (P.coeff a) * ∏ i, x i ^ a i

theorem term_value (hc : ConstantUnits k V) (P : MvPolynomial (Fin n) k)
    {a : Fin n →₀ ℕ} (ha : a ∈ P.support) :
    V.valuation (term x P a) = powerValue V x a := by
  rw [term,map_mul,hc _ (mem_support_iff.mp ha),one_mul]
  rfl

theorem initial_term (hc : ConstantUnits k V) (hx : ∀ i, x i ≠ 0)
    (hi : Function.Injective (powerValue V x)) {P : MvPolynomial (Fin n) k} (hp : P ≠ 0) :
    ∃ a ∈ P.support, (∀ i ∈ P.support, powerValue V x i ≤ powerValue V x a) ∧
      V.valuation (aeval x P) = powerValue V x a ∧
      V.valuation (aeval x P - term x P a) < powerValue V x a := by
  have hn : P.support.Nonempty := support_nonempty.mpr hp
  obtain ⟨a,ha,hm⟩ := exists_max_image _ (powerValue V x) hn
  have hh (i) (h : i ∈ P.support \ {a}) :
      V.valuation (term x P i) < powerValue V x a := by
    obtain ⟨he,hne⟩ := mem_sdiff.mp h
    rw [term_value hc _ he]
    exact lt_of_le_of_ne (hm i he) (hi.ne (fun heq => hne (mem_singleton.mpr heq)))
  have hz : powerValue V x a ≠ 0 :=
    (map_ne_zero _).mpr (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i))
  have hs : aeval x P = ∑ i ∈ P.support, term x P i := eval₂_eq' ..
  have ht : V.valuation (aeval x P - term x P a) < powerValue V x a := by
    rw [hs,sum_eq_add_sum_diff_singleton ha,add_sub_cancel_left]
    exact V.valuation.map_sum_lt hz hh
  refine ⟨a,ha,hm,?_,ht⟩
  have he := V.valuation.map_add_eq_of_lt_right
    (show V.valuation (aeval x P - term x P a) < V.valuation (term x P a) by
      rwa [term_value hc _ ha])
  rwa [sub_add_cancel,term_value hc _ ha] at he

theorem independent_of_values (hc : ConstantUnits k V) (hx : ∀ i, x i ≠ 0)
    (hi : Function.Injective (powerValue V x)) : AlgebraicIndependent k x := by
  apply algebraicIndependent_iff.mpr
  intro P hp
  by_contra hn
  obtain ⟨a,_,_,he,_⟩ := initial_term hc hx hi hn
  rw [hp,map_zero] at he
  exact ((map_ne_zero V.valuation).mpr (prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero (a i) (hx i)))) he.symm

end Septic.Torus
