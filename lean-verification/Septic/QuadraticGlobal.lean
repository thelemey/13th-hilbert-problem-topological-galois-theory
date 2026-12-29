import Septic.QuadraticTransfer
import Septic.TotalContacts
import Septic.FixedTransfer

/-! Записка 51. Отсутствие движения на кривой для любой фиксированной квадратичной дроби. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
variable {k : Type} [Field k] [Algebra k M]
namespace DegreeTwo
variable {R : DegreeTwo M}

open IntermediateField
variable [CharZero k] [CharZero M] [IsAlgClosed k]

theorem constant (Q : DegreeTwo k) (H : (Q.map (algebraMap k M)).Matches x t) (h : CurveField k M)
    (ht : crossField k t ≤ ⊥) (hx : Hamilton x) (hp : ∏ i, x i = -1) (i : Label) :
    IsAlgebraic k (x i) := by
  by_contra hn
  let G := Q.map (algebraMap k M)
  let R := (univ : Finset (Label × Label)).image fun z => t z.1 - t z.2
  obtain ⟨S,hs,hu⟩ := h.support (insert (x i) (R ∪ univ.image (G.den ∘ x)))
  have hh (v) (hv : v ∈ S) (a) (ha : a ∈ (⊥ : IntermediateField k M)) :
      a ∈ v.valuationSubring := by
    obtain ⟨z,rfl⟩ := mem_bot.mp ha
    exact (hs v hv).2 z
  have he (j) : ∑ v ∈ S, (poleOrder v (t j) : ℤ) = ∑ v ∈ S, (poleOrder v (x j) : ℤ) := by
    have hu' := h.sum hs (hu (G.den (x j)) (mem_insert_of_mem
      (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩))))
    have he' (v) (hv : v ∈ S) :
        2*(poleOrder v (t j) : ℤ) =
        2*(poleOrder v (x j) : ℤ) + placeOrder v (G.den (x j)) :=
      (pole_square v _).symm.trans ((good_map Q (hs v hv)).order (H.1 j) (H.2.1 j))
    have hg := sum_congr (s₁:=S) rfl he'
    rw [sum_add_distrib,hu',add_zero,← mul_sum,← mul_sum] at hg
    omega
  have ht' := total_sum (S:=S) (t:=t) (fun j l => h.sum hs (hu _ (by
    exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨(j,l),mem_univ _,rfl⟩)))))
  simp only [he] at ht'
  have bound (v) (hv : v ∈ S) : total (contact v t) ≤ 11 * mass v x := by
    obtain ⟨φ,_⟩ := residue_embedding (hh v hv)
    letI : CharZero (Resid v.valuationSubring) :=
      residue_charZero (φ.comp (algebraMap k _))
    have hi : Function.Injective t := fun _ _ he => H.2.2 (congrArg (fun z => z^2) he)
    exact local_bound hx hp (contacts (k:=k) hi (fun a ha => hh v hv a (ht ha)))
      (H.transfer (good_map Q (hs v hv)))
  have hu' := sum_le_sum bound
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

end DegreeTwo

end Septic.Parameters
