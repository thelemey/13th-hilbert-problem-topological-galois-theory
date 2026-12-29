import Septic.SevenRelations
import Septic.NinetyPolynomial

/-! Записка 54. §3. Перестановка двух меток обращает отношение. Корень седьмой степени из единицы при этом остаётся неподвижным. -/
namespace Septic.Frobenius
open Finset Polynomial Ninety IntermediateField
open scoped Classical
variable {k R : Type} [Field k] [Field R] [Algebra k R] [IsAlgClosed k]
    {τ : A7 →* (R ≃ₐ[k] R)} {z : Label → R} {b t a : R}

theorem fixes_algebraic (σ : R ≃ₐ[k] R) {v : R} (ha : IsAlgebraic k v) : σ v = v := by
  have hh := mem_algebraicClosure_iff.mpr ha
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k R)] at hh
  obtain ⟨x,rfl⟩ := mem_bot.mp hh
  exact σ.commutes x

theorem fixed_inverse (σ : R ≃ₐ[k] R) {v : R} (hv : v^7 = 1) (he : σ v = v⁻¹) : v = 1 := by
  have h : IsAlgebraic k v := IsAlgebraic.of_pow (n:=7) (by decide)
    (by rw [hv];exact isAlgebraic_one)
  have hn : v ≠ 0 := by
    rintro rfl
    norm_num at hv
  rw [fixes_algebraic σ h] at he
  have hh : v^2 = 1 := by
    rw [pow_two]
    exact (congrArg (v*·) he).trans (mul_inv_cancel₀ hn)
  calc
    v = (v^2)^3 * v := by rw [hh,one_pow,one_mul]
    _ = v^7 := by ring
    _ = 1 := hv

theorem ratios_constant (he : ∀ g i j, τ g (z i / z j) = z (g • i) / z (g • j))
    (ht : ∀ i, z i ^ 7 = t) (hn : t ≠ 0) : ∀ i j, z i = z j := by
  intro i j
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨g,hg,hg'⟩ := SevenRelations.two i j j i hij (Ne.symm hij)
  have h₇ : (z i / z j)^7 = 1 := by rw [div_pow,ht,ht,div_self hn]
  have h₁ : z i / z j = 1 := fixed_inverse (τ g) h₇ (by rw [he,hg,hg',inv_div])
  have hj : z j ≠ 0 := by
    intro hh
    apply hn
    rw [← ht j,hh,zero_pow (by decide : (7:ℕ) ≠ 0)]
  exact (div_eq_one_iff_eq hj).mp h₁

omit [IsAlgClosed k] in
theorem collision (he : ∀ g i, τ g (z i) = z (g • i)) (hi : ¬ Function.Injective z) :
    ∀ i j, z i = z j := by
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨i,j,h,hij⟩ := hi
  intro r s
  by_cases hrs : r = s
  · rw [hrs]
  obtain ⟨g,rfl,rfl⟩ := SevenRelations.two i j r s hij hrs
  rw [← he,← he,h]

end Septic.Frobenius
