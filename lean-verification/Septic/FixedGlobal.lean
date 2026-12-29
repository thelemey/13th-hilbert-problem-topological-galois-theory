import Septic.FixedTransfer
import Septic.TotalContacts

/-! Записка 51. Неподвижность всех корней на произвольном поле кривой. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
open IntermediateField
variable {k : Type} [Field k] [Algebra k M] {D : IntermediateField k M}
    {u : Label → M}

variable [CharZero k] [CharZero M] [IsAlgClosed k]
    {S : Finset (Valuation M ℤᵐ⁰)}

omit [CharZero k] [CharZero M] [IsAlgClosed k] in
theorem Arrow.sum (B : Arrow D x y) (hv : ∀ v ∈ S, ∀ a ∈ D, a ∈ v.valuationSubring) (i : Label)
    (hd : ∑ v ∈ S, placeOrder v (B.den i) = 0) :
    ∑ v ∈ S, (poleOrder v (y i) : ℤ) = ∑ v ∈ S, (poleOrder v (x i) : ℤ) := by
  have he := sum_congr (s₁ := S) rfl (fun v hv' => (B.good (hv v hv')).poles (B.rel i))
  unfold Arrow.den at hd
  rw [he,sum_add_distrib,hd,add_zero]

omit [CharZero k] [CharZero M] [IsAlgClosed k] in
theorem SquareData.sum (H : SquareData D x y t) (hv : ∀ v ∈ S, ∀ a ∈ D, a ∈ v.valuationSubring)
    (i : Label) (hb : ∑ v ∈ S, placeOrder v (H.B.den i) = 0)
    (hc : ∑ v ∈ S, placeOrder v (H.C.den i) = 0) :
    ∑ v ∈ S, (poleOrder v (t i) : ℤ) = ∑ v ∈ S, (poleOrder v (x i) : ℤ) := by
  have he := H.C.sum hv i hc
  simp only [pole_square,← mul_sum] at he
  rw [← H.B.sum hv i hb]
  omega

theorem SquareData.constant (H : SquareData D x y t) (h : CurveField k M) (hD : D ≤ ⊥)
    (ht : crossField k t ≤ ⊥) (hx : Hamilton x) (hp : ∏ i, x i = -1) (i : Label) :
    IsAlgebraic k (x i) := by
  by_contra hn
  let R := (univ : Finset (Label × Label)).image fun z => t z.1 - t z.2
  obtain ⟨S,hs,hu⟩ := h.support (insert (x i) (R ∪ (univ.image H.B.den ∪ univ.image H.C.den)))
  have hh (v) (hv : v ∈ S) (a) (ha : a ∈ (⊥ : IntermediateField k M)) :
      a ∈ v.valuationSubring := by
    obtain ⟨z,rfl⟩ := mem_bot.mp ha
    exact (hs v hv).2 z
  have hd (v) (hv : v ∈ S) (a) (ha : a ∈ D) := hh v hv a (hD ha)
  have he (j) := H.sum hd j
    (h.sum hs (hu (H.B.den j) (by simp))) (h.sum hs (hu (H.C.den j) (by simp)))
  have ht' := total_sum (S:=S) (t:=t) (fun j l => h.sum hs (hu _ (by
    exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨(j,l),mem_univ _,rfl⟩)))))
  simp only [he] at ht'
  have hu' := sum_le_sum (s:=S) (fun v hv =>
    H.bound (hd v hv) (fun a ha => hh v hv a (ht ha)) hx hp)
  rw [← mul_sum,ht'] at hu'
  unfold mass at hu'
  rw [sum_comm (s:=S)] at hu'
  have hpos := h.positive hs (hu _ (mem_insert_self _ _)) hn
  have hn' : 0 < ∑ v ∈ S, (poleOrder v (x i) : ℤ) := by
    rw [← Nat.cast_sum]
    exact Int.natCast_pos.mpr hpos
  have hk := single_le_sum (f:=fun j => ∑ v ∈ S, (poleOrder v (x j) : ℤ))
    (fun _ _ => sum_nonneg fun _ _ => Int.natCast_nonneg _) (mem_univ i)
  dsimp only at hk
  omega

end Septic.Parameters
