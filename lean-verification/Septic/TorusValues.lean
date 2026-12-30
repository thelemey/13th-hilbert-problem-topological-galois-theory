import Septic.TorusParity

/-! Записка 57. §2. Независимость значений знаковых собственных векторов в группе нормирования. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}
variable {V : ValuationSubring Ω} {x : Fin n → Ω}

theorem laurent_trivial (h₂ : (2 : Resid V) ≠ 0) (hi : Inertial V σ) (hf : Flips σ x)
    (a : Fin n → ℤ) (ha : V.valuation (laurent x a) = 1) : a = 0 := by
  obtain ⟨N,hN⟩ : ∃ N : ℕ, ∀ i, (a i).natAbs ≤ N :=
    ⟨univ.sup (fun i => (a i).natAbs),fun i => le_sup (f:=fun i => (a i).natAbs) (mem_univ i)⟩
  induction N generalizing a with
  | zero =>
    funext i
    have := hN i
    change a i = 0
    omega
  | succ N ih =>
    choose b hb using laurent_even h₂ hi hf a ha
    have he : laurent x a = laurent x b ^ 2 := by
      unfold laurent
      rw [← prod_pow]
      apply prod_congr rfl
      intro i _
      rw [show a i = b i * (2:ℤ) by have := hb i;omega,zpow_mul]
      exact zpow_natCast _ 2
    rw [he,map_pow] at ha
    have hc : b = 0 := ih b
      ((pow_eq_one_iff_of_nonneg zero_le' (by decide : (2:ℕ) ≠ 0)).mp ha)
      (fun i => by have := hN i;have := hb i;omega)
    ext i
    rw [hb,hc]
    simp

noncomputable def powerValue (V : ValuationSubring Ω) (x : Fin n → Ω) (a : Fin n →₀ ℕ) :=
  V.valuation (∏ i, x i ^ a i)

theorem independent_values (h₂ : (2 : Resid V) ≠ 0) (hi : Inertial V σ)
    (hf : Flips σ x) (hx : ∀ i, x i ≠ 0) : Function.Injective (powerValue V x) := by
  intro a b hab
  have he : laurent x (fun i => (a i:ℤ) - b i) =
      (∏ i, x i ^ a i)/(∏ i, x i ^ b i) := by
    unfold laurent
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro i _
    rw [zpow_sub₀ (hx i),zpow_natCast,zpow_natCast]
  have hv : V.valuation (laurent x (fun i => (a i:ℤ) - b i)) = 1 := by
    unfold powerValue at hab
    rw [he,map_div₀,hab,div_self]
    exact ((map_ne_zero _).mpr (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)))
  have ht := laurent_trivial h₂ hi hf _ hv
  ext i
  have hu : (a i:ℤ) - b i = 0 := congrFun ht i
  omega

end Septic.Torus
