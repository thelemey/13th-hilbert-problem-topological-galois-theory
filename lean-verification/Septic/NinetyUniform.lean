import Septic.NinetyFrame
import Septic.TameConjugacy

/-! Записка 52. Перенос границ на весь слой и порядки линейного множителя параметра. -/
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
variable {B : Layers l s} {d : ι → ℤ} {j : ι}
variable [IsAlgClosed k] [CharZero k] [CharZero M] (m₀ : Model l s z)

def Uniform (V : Submodule k⟮s⟯ (ι → M)) : Prop :=
  ∀ u ∈ V, ∀ (w : Place k M) (g : M ≃ₐ[k⟮s⟯] M) (n : ℤ),
    BoundedAt w n u → BoundedAt (g • w) n u

omit [CharZero k] [CharZero M] [IsAlgClosed k] in
theorem small_iff : w.val (algebraMap k M a - s) < 1 ↔ Value w s a := by
  rw [value_iff,← neg_sub,w.val.map_neg]

omit [CharZero k] [CharZero M] [IsAlgClosed k] in
theorem outside_fiber (hw : w.val s ≤ 1) (ha : ¬Value w s a) :
    placeOrder w.val (algebraMap k M a - s) = 0 := by
  exact order_of_unit _ (le_antisymm (w.val.map_sub_le (w.property.2 a) hw)
    (le_of_not_gt (mt small_iff.mp ha)))

omit [CharZero k] [CharZero M] [IsAlgClosed k] in
theorem linear_pole (hw : 1 < w.val s) (a : k) :
    placeOrder w.val (algebraMap k M a - s) = placeOrder w.val s := by
  rw [placeOrder,← neg_sub,w.val.map_neg,val_shift hw (w.property.2 a),placeOrder]

include m₀

omit [DecidableEq ι] [Fintype ι] in
theorem Uniform.finite (h : Uniform V) (hu : u ∈ V)
    (hw : Value w s a) (hb : BoundedAt w (-B.coeff w.val + n) u)
    {p : Place k M} (hp : Value p s a) : BoundedAt p (-B.coeff p.val + n) u := by
  haveI := m₀.properties.2.1
  obtain ⟨g,rfl⟩ := full_orbit m₀.properties.1 (shift_transcendental m₀.trans a)
    (shift_parameter s a) (small_iff.mpr hw) p (small_iff.mpr hp)
  rw [B.invariant_coeff]
  exact h u hu w g _ hb

omit [DecidableEq ι] [Fintype ι] in
theorem Uniform.infinity (h : Uniform V) (hu : u ∈ V)
    (hw : 1 < w.val s) (hb : BoundedAt w n u)
    {p : Place k M} (hp : 1 < p.val s) : BoundedAt p n u := by
  haveI := m₀.properties.2.1
  have hz (q : Place k M) (hq : 1 < q.val s) : q.val s⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hq
  obtain ⟨g,rfl⟩ := full_orbit m₀.properties.1 (inverse_transcendental m₀.trans)
    (inverse_parameter k s) (hz w hw) p (hz p hp)
  exact h u hu w g _ hb

end Septic.Ninety
