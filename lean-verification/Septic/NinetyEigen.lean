import Septic.NinetyWeights
import Septic.TameCharacter

/-! Записка 52. Из действия образующего на функциях следуют сравнения порядков с собственными весами. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {m n e : ℤ} {π : M} {ι : Type} [Fintype ι]
open Matrix
variable [DecidableEq ι] {A : Matrix ι ι M} {C : Matrix ι ι k} {r : ι → ℤ}
variable {V : Submodule k⟮s⟯ (ι → M)} {u : ι → M}

theorem eigen_order {D : IntermediateField k M}
    {χ : inertia D w →* k} (hi : Function.Injective χ) (g : inertia D w)
    (ht : ∀ x : M, x ≠ 0 → Value w (g.val x / x) (χ g ^ placeOrder w.val x))
    (hx : x ≠ 0) {j : ℤ} (he : g.val x = algebraMap k M (χ g ^ (-j)) * x) :
    placeOrder w.val x ≡ -j [ZMOD (orderOf g : ℤ)] := by
  have hh := ht x hx
  rw [he,mul_div_cancel_right₀ _ hx] at hh
  apply (zpow_eq_zpow_iff_modEq).mp
  apply hi
  rw [map_zpow,map_zpow]
  exact unique hh (value_const _ _)

def eigen_chart {χ : inertia k⟮s⟯ w →* k} (hi : Function.Injective χ) (g : inertia k⟮s⟯ w)
    (ht : ∀ x : M, x ≠ 0 → Value w (g.val x / x) (χ g ^ placeOrder w.val x))
    (he : (orderOf g : ℤ) = e) (hp : 0 < e) (hc : C.det ≠ 0) (j : ι → ℤ)
    (hu : ∀ u ∈ V, ∀ i, g.val ((liftMatrix M C *ᵥ u) i) =
      algebraMap k M (χ g ^ (-j i)) * (liftMatrix M C *ᵥ u) i) : WeightChart w V e where
  positive := hp
  matrix := C
  invertible := hc
  weight := j
  congruent u hv i hn := by rw [← he]; exact eigen_order hi g ht hn (hu u hv i)

noncomputable def ordinary_chart (w : Place k M) (V : Submodule k⟮s⟯ (ι → M)) :
    WeightChart w V 1 where
  positive := by decide
  matrix := 1
  invertible := by simp
  weight := fun _ => 0
  congruent _ _ _ _ := by simp [Int.ModEq]

end Septic.Ninety
