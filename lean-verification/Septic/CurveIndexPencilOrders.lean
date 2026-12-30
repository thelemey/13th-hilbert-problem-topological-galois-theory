import Septic.CurveIndexPencilDegree
import Septic.CurveIndexPencilInfinity
import Septic.NinetyLayers

/-! Записка 04. §§4, 7. Порядки параметра во всех точках поля меток. -/
namespace Septic.CurveIndex
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Finset Polynomial
open scoped Classical
variable {M : Type} [Field M] {j : ℕ} {s x y : M}
open Module IntermediateField
open scoped IntermediateField WithZero
variable {k : Type} [Field k] [Algebra k M] {v : Valuation M ℤᵐ⁰}
open Equiv MulAction Ninety
variable {z : Label → M}
open Pic
variable {w : Place k M} {a b : k} {u : Label → k}
variable {S : Finset (Valuation M ℤᵐ⁰)} {d : Derivation k M M}
variable [CharZero k] [CharZero M] [IsAlgClosed k] (m : PencilModel k j s z)
include m

theorem PencilModel.finite_order (hs : Value w s a) :
    placeOrder w.val (algebraMap k M a - s) =
      if a = 0 then 7 else if a = criticalParameter j k then 2 else 1 := by
  obtain ⟨h,hg,_⟩ := m.fields
  letI := hg
  rw [finite_index h m.trans hs,
    pencil_finite_index m.shape h m.trans m.roots m.inj (Ninety.generated m.gen) hs]
  split_ifs <;> rfl

theorem PencilModel.pole_order (hv : CurvePlace k v) (hn : placeOrder v s < 0) :
    placeOrder v s = -(↑(Nat.lcm (7-j) j):ℤ) := by
  obtain ⟨h,hg,_⟩ := m.fields
  letI := hg
  have hh : 1 < v s := lt_of_not_ge fun he => hn.not_ge (order_nonneg _ he)
  have he := infinite_index (w:=⟨v,hv⟩) h m.trans hh
  rw [pencil_infinity (w:=⟨v,hv⟩) m.shape h m.trans m.roots m.inj (Ninety.generated m.gen) hh] at he
  exact eq_neg_of_neg_eq he

theorem PencilModel.finite_size (h : FiniteLayer s a S)
    (ht : ∑ v ∈ S, placeOrder v (algebraMap k M a - s) = (finrank k⟮s⟯ M : ℤ)) :
    (S.card : ℤ) * (if a = 0 then 7 else if a = criticalParameter j k then 2 else 1) = 5040 := by
  have hh (v) (hv : v ∈ S) := m.finite_order (finite_value h hv)
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,m.degree] at ht
  exact ht

end Septic.CurveIndex
