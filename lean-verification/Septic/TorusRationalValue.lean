import Septic.TorusMonomialPlace

/-! Записка 57. §2. Автоморфизмы, сохраняющие одинаковые положительные степени координат, сохраняют нормирование на поле координат. -/
namespace Septic.Torus
open Finset HasseWitt
open scoped Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {V : ValuationSubring Ω} {n : ℕ} {x y : Fin n → Ω} {a b : Ω}

open MvPolynomial IntermediateField
variable {σ : Ω ≃ₐ[k] Ω}

theorem preserved_value_pow {q : ℕ} (hq : q ≠ 0) (hc : ConstantUnits k V) (hx : ∀ i, x i ≠ 0)
    (hi : Function.Injective (powerValue V x)) (hs : ∀ i, σ (x i ^ q) = x i ^ q)
    (P : MvPolynomial (Fin n) k) : V.valuation (σ (aeval x P)) = V.valuation (aeval x P) := by
  by_cases hp : P = 0
  · rw [hp,map_zero,map_zero]
  let y := σ ∘ x
  have hy (i) : y i ≠ 0 := (map_ne_zero _).mpr (hx i)
  have he : powerValue V y = powerValue V x := by
    funext a
    unfold powerValue
    rw [map_prod,map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [map_pow,map_pow]
    have hv : V.valuation (y i) = V.valuation (x i) := by
      apply (pow_left_inj₀ zero_le' zero_le' hq).mp
      rw [← map_pow,← map_pow,show y i ^ q = x i ^ q by simp only [y,Function.comp_apply,← map_pow,hs]]
    rw [hv]
  obtain ⟨d,hd,hm,hv,_⟩ := initial_term hc hx hi hp
  obtain ⟨e,he',hm',hv',_⟩ := initial_term hc hy (he.symm ▸ hi) hp
  rw [he] at hm' hv'
  have hf : σ (aeval x P) = aeval y P := by
    rw [aeval_def,eval₂_eq',aeval_def,eval₂_eq',map_sum]
    apply sum_congr rfl
    intro i _
    simp only [map_mul,σ.commutes,map_prod,map_pow,y,Function.comp_apply]
  rw [hf,hv',hv]
  exact le_antisymm (hm _ he') (hm' _ hd)

theorem rational_value_pow {q : ℕ} (hq : q ≠ 0) (hc : ConstantUnits k V) (hx : ∀ i, x i ≠ 0)
    (hi : Function.Injective (powerValue V x)) (hs : ∀ i, σ (x i ^ q) = x i ^ q)
    (ha : a ∈ generated k x) : V.valuation (σ a) = V.valuation a := by
  obtain ⟨P,Q,rfl⟩ := (mem_adjoin_range_iff k x _).mp ha
  rw [map_div₀,map_div₀,map_div₀,preserved_value_pow hq hc hx hi hs,preserved_value_pow hq hc hx hi hs]

theorem preserved_value (hc : ConstantUnits k V) (hx : ∀ i, x i ≠ 0)
    (hi : Function.Injective (powerValue V x)) (hs : ∀ i, σ (x i ^ 2) = x i ^ 2)
    (P : MvPolynomial (Fin n) k) : V.valuation (σ (aeval x P)) = V.valuation (aeval x P) :=
  preserved_value_pow (by decide : (2:ℕ) ≠ 0) hc hx hi hs P

theorem rational_value (hc : ConstantUnits k V) (hx : ∀ i, x i ≠ 0)
    (hi : Function.Injective (powerValue V x)) (hs : ∀ i, σ (x i ^ 2) = x i ^ 2)
    (ha : a ∈ generated k x) : V.valuation (σ a) = V.valuation a :=
  rational_value_pow (by decide : (2:ℕ) ≠ 0) hc hx hi hs ha

end Septic.Torus
