import Septic.NinetySpectrum

/-! Записка 52. Одинаковые веса во всех точках орбиты. -/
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

theorem translate_matrix (hu : u ∈ descended ρ) (g : M ≃ₐ[k⟮s⟯] M) (C : Matrix ι ι k) :
    g.symm ∘ (liftMatrix M (C * ρ g⁻¹) *ᵥ u) = liftMatrix M C *ᵥ u := by
  rw [commute_action,action_fixed ρ hu,show g.symm = g⁻¹ from rfl,inv_inv,
    mulVec_mulVec,liftMatrix,liftMatrix,← map_mul,mul_assoc,← map_mul,
    inv_mul_cancel,map_one,mul_one]
  rfl

noncomputable def translate_chart (g : M ≃ₐ[k⟮s⟯] M) (P : WeightChart w (descended ρ) e) :
    WeightChart (g • w) (descended ρ) e where
  positive := P.positive
  weight := P.weight
  matrix := P.matrix * ρ g⁻¹
  invertible := by rw [det_mul]; exact mul_ne_zero P.invertible (det_repr_ne ρ _)
  congruent u hu i hn := by
    have hh := congrFun (translate_matrix ρ hu g P.matrix) i
    rw [Function.comp_apply] at hh
    have ht := (_root_.map_ne_zero g.symm).mpr hn
    rw [hh] at ht
    rw [placeOrder,action_value,hh]
    exact P.congruent u hu i ht

theorem transport_length {q : Place k M} (h : q ∈ MulAction.orbit (M ≃ₐ[k⟮s⟯] M) w)
    (P : WeightChart w (descended ρ) e) (n : ℤ) :
    ∃ Q : WeightChart q (descended ρ) e, Q.length n = P.length n := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨translate_chart ρ g P,rfl⟩

end Septic.Ninety
