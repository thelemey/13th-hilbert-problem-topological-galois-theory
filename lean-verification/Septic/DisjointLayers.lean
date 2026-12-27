import Septic.EqualSigns

/-! Записка 46. Отсутствие отметок равносильно непересечению
носителей семи пар дивизоров. В этом случае все кратности чётны. -/
namespace Septic
open Finset IntermediateField
open scoped WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {S : Finset (Valuation M ℤᵐ⁰)}
    {y t : Label → M} {p q s : M} {g : ℕ} {v : Valuation M ℤᵐ⁰}
    {d : Valuation M ℤᵐ⁰ → SignProfile}

variable {D : IntermediateField k M}

def Unmarked (D : IntermediateField k M) (t : Label → M) (p q : M) : Prop :=
  ∀ v : Valuation M ℤᵐ⁰, CurvePlace D v → 0 < diagonalOrder v p q →
    ∀ i, fiberMult v p (t i) = 0

def DisjointLayers (D : IntermediateField k M) (t : Label → M) (p q : M) : Prop :=
  ∀ v : Valuation M ℤᵐ⁰, CurvePlace D v → ∀ i,
    fiberMult v p (t i) = 0 ∨ fiberMult v q (t i) = 0

def EvenLayers (D : IntermediateField k M) (t : Label → M) (p : M) : Prop :=
  ∀ v : Valuation M ℤᵐ⁰, CurvePlace D v → ∀ i, 2 ∣ fiberMult v p (t i)

namespace BranchFiber
variable (h : BranchFiber y t p q s) (ht : ∀ i, t i ∈ D)
include h

theorem marked_iff (i : Label) (hi : v (t i) ≤ 1) (hm : 0 < fiberMult v p (t i)) :
    0 < diagonalOrder v p q ↔ 0 < fiberMult v q (t i) := by
  have hp := (order_pos v (h.left i)).mp (by unfold fiberMult at hm;omega)
  have he : v p ≤ 1 := by
    have hh := v.map_sub_le hi hp.le
    rwa [sub_sub_cancel] at hh
  have h₀ : poleOrder v p = 0 := by
    have hh := order_nonneg _ he
    unfold poleOrder
    omega
  constructor
  · intro hn
    have hq : v q ≤ 1 := by
      by_contra! hq
      have hh := v.map_sub_eq_of_lt_right (he.trans_lt hq)
      have hh' : placeOrder v (p-q) = placeOrder v q := by rw [placeOrder,hh,placeOrder]
      rw [diagonalOrder,h₀,hh',poleOrder] at hn
      have hu := order_of_pole v hq
      omega
    have hu := order_nonneg _ hq
    rw [diagonalOrder,h₀,poleOrder] at hn
    have hh := (order_pos v (sub_ne_zero.mpr h.distinct)).mp (by omega)
    have ha := (v.map_add _ _).trans_lt (max_lt hp hh)
    rw [sub_add_sub_cancel] at ha
    have hb := (order_pos v (h.right i)).mpr ha
    unfold fiberMult
    omega
  · intro hn
    have hq := (order_pos v (h.right i)).mp (by unfold fiberMult at hn;omega)
    have hh := (v.map_sub _ _).trans_lt (max_lt hq hp)
    rw [sub_sub_sub_cancel_left] at hh
    have ht' := (order_pos v (sub_ne_zero.mpr h.distinct)).mpr hh
    unfold diagonalOrder
    omega

include ht
theorem disjoint_iff : DisjointLayers D t p q ↔ Unmarked D t p q := by
  constructor
  · intro ha w hw ho i
    by_contra! hn
    have hh := (h.marked_iff i (hw.2 ⟨_,ht i⟩) (Nat.pos_of_ne_zero hn)).mp ho
    exact hh.ne' ((ha w hw i).resolve_left hn)
  · intro ha w hw i
    by_cases he : fiberMult w p (t i) = 0
    · exact .inl he
    exact .inr (by
      by_contra! hn
      have hh := (h.marked_iff i (hw.2 ⟨_,ht i⟩) (Nat.pos_of_ne_zero he)).mpr
        (Nat.pos_of_ne_zero hn)
      exact he (ha w hw hh i))

theorem even_layers (ha : DisjointLayers D t p q) : EvenLayers D t p ∧ EvenLayers D t q := by
  have hh (w) (hw : CurvePlace D w) (i) :
      2 ∣ fiberMult w p (t i) ∧ 2 ∣ fiberMult w q (t i) := by
    have hc : ∀ a ∈ D, a ∈ w.valuationSubring := fun a ha => hw.2 ⟨a,ha⟩
    have he := h.fiber_parity (constant_sep hc ht h.inj) i
    rcases ha w hw i with he|he <;> omega
  exact ⟨fun w hw i => (hh w hw i).1,fun w hw i => (hh w hw i).2⟩

end BranchFiber
end Septic
