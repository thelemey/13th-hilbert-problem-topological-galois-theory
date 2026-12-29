import Septic.NinetySemilinear
import Septic.NinetyEigen

/-! Записка 52. От спектра одной матрицы к сравнению порядков в выбранной точке. -/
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
variable (ρ : (M ≃ₐ[k⟮s⟯] M) →* Matrix ι ι k)

def SpectrumAt (A : Matrix ι ι k) (t : k) (j : ι → ℕ) : Prop :=
  ∃ C : Matrix ι ι k, C.det ≠ 0 ∧ ∀ i p, (C*A) i p = t^(j i)*C i p

theorem spectrum_chart {χ : inertia k⟮s⟯ w →* k} (hi : Function.Injective χ)
    (g : inertia k⟮s⟯ w)
    (ht : ∀ h : inertia k⟮s⟯ w, ∀ x : M, x ≠ 0 →
      Value w (h.val x / x) (χ h ^ placeOrder w.val x))
    (he : (orderOf g : ℤ) = e) (hp : 0 < e) {j : ι → ℕ}
    (hs : SpectrumAt (ρ g.val) (χ g) j) :
    ∃ P : WeightChart w (descended ρ) e, P.weight = fun i => (j i : ℤ) := by
  obtain ⟨C,hc,hC⟩ := hs
  have hh (u : ι → M) (hu : u ∈ descended ρ) (i : ι) :
      (g⁻¹).val ((liftMatrix M C *ᵥ u) i) =
      algebraMap k M (χ (g⁻¹) ^ (-(j i : ℤ))) * (liftMatrix M C *ᵥ u) i := by
    have hz : χ (g⁻¹) ^ (-(j i : ℤ)) = χ g ^ j i := by
      rw [← map_zpow,inv_zpow,zpow_neg,inv_inv,zpow_natCast,map_pow]
    change ((g⁻¹).val ∘ (liftMatrix M C *ᵥ u)) i = _
    rw [commute_action,action_fixed ρ hu,Subgroup.coe_inv,inv_inv,mulVec_mulVec,
      liftMatrix,liftMatrix,← map_mul,hz]
    change ∑ p, algebraMap k M ((C * ρ g.val) i p) * u p =
      algebraMap k M _ * ∑ p, algebraMap k M (C i p) * u p
    simp only [hC,map_mul,mul_assoc,mul_sum]
  exact ⟨eigen_chart hi g⁻¹ (ht g⁻¹) (by rw [orderOf_inv,he]) hp hc
    (fun i => (j i : ℤ)) hh,rfl⟩

theorem det_repr_ne (g : M ≃ₐ[k⟮s⟯] M) : (ρ g).det ≠ 0 := by
  have h : (ρ g).det * (ρ g⁻¹).det = 1 := by
    rw [← det_mul,← map_mul,mul_inv_cancel,map_one,det_one]
  exact left_ne_zero_of_mul_eq_one h

end Septic.Ninety
