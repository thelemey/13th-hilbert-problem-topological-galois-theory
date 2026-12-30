import Septic.TorusCyclicUnit

/-! Записка 57. §2. Независимость значений при независимых циклических характерах. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {G : Type} [Group G] {σ : G →* (Ω ≃ₐ[k] Ω)}
    {D E F : IntermediateField k Ω} {z : Ω} {n m d : ℕ}
variable {V : ValuationSubring Ω} {x : Fin n → Ω} {p : ℕ} (ξ : RootCharacter k p)

theorem cyclic_laurent (hp : p.Prime) (hc : ConstantUnits k V)
    (hi : Inertial V σ) (hf : Scales ξ σ x)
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
    choose b hb using exponent_dvd ξ hc hi hf a ha
    have he : laurent x a = laurent x b ^ p := by
      unfold laurent
      rw [← prod_pow]
      apply prod_congr rfl
      intro i _
      rw [hb,mul_comm,zpow_mul,zpow_natCast]
    rw [he,map_pow] at ha
    have hN' (i) : (b i).natAbs ≤ N := by
      have hh := hN i
      rw [hb,Int.natAbs_mul,Int.natAbs_natCast] at hh
      have := (Nat.mul_le_mul_right (b i).natAbs hp.two_le).trans hh
      omega
    have hz := ih b ((pow_eq_one_iff_of_nonneg zero_le' hp.ne_zero).mp ha) hN'
    ext i
    rw [hb,hz]
    simp

theorem cyclic_values (hp : p.Prime) (hc : ConstantUnits k V) (hi : Inertial V σ)
    (hf : Scales ξ σ x) (hx : ∀ i, x i ≠ 0) : Function.Injective (powerValue V x) := by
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
  have ht := cyclic_laurent ξ hp hc hi hf _ hv
  ext i
  have hu : (a i:ℤ) - b i = 0 := congrFun ht i
  omega

end Septic.Torus
