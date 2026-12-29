import Septic.ExtremeReduction
import Septic.ContactSum

/-! Записка 51. Локальный подсчёт. Суммарная кратность совпадений ограничена одиннадцатикратной суммой полюсов. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}

def Transfer (v : Valuation M ℤᵐ⁰) (x t : Label → M) : Prop :=
  ∀ e n i j l, Extreme v x e n i j l → ∀ m, Pattern (contact v t) e m →
    m ≤ 2*n ∧ (n < m → ∀ r, (poleOrder v (x r) : ℤ) < n →
      contact v t i r ≤ 2*poleOrder v (x r))

theorem mass_nonneg (v : Valuation M ℤᵐ⁰) (x : Label → M) : 0 ≤ mass v x :=
  sum_nonneg fun _ _ => Int.natCast_nonneg _

theorem six_mass {e : Label} (h : ∀ i, i ≠ e → m ≤ 2*(poleOrder v (x i) : ℤ)) :
    3*m ≤ mass v x := by
  have hh := sum_le_sum (s := univ.erase e)
    (fun i hi => h i (ne_of_mem_erase hi))
  rw [sum_const,card_erase_of_mem (mem_univ e),← mul_sum] at hh
  have hn : Fintype.card Label = 7 := by decide
  rw [card_univ,hn] at hh
  rw [nsmul_eq_mul] at hh
  change (6:ℤ)*m ≤ 2 * ∑ i ∈ univ.erase e, (poleOrder v (x i) : ℤ) at hh
  unfold mass
  rw [← add_sum_erase _ _ (mem_univ e)]
  omega

theorem local_bound [CharZero M] [CharZero (Resid v.valuationSubring)]
    (hx : Hamilton x) (hp : ∏ i, x i = -1) (ht : Contacts (contact v t)) (hf : Transfer v x t) :
    total (contact v t) ≤ 11*mass v x := by
  obtain ⟨e,m,hm⟩ := ht.pattern
  obtain ⟨n,i,j,l,he⟩ := extreme (v:=v) hx hp e
  have hn := he.four
  have hv := he.nonneg
  rcases le_or_gt m n with hl|hl
  · have hh := hm.total_le
    omega
  obtain ⟨hb,hd⟩ := hf e n i j l he m hm
  have hn' : 0 < n := by omega
  have hu (r) (hr : r ≠ e) : m ≤ 2*(poleOrder v (x r) : ℤ) := by
    by_cases h : (poleOrder v (x r) : ℤ) < n
    · have hie : i ≠ r := by rintro rfl; rw [he.pole] at h; exact lt_irrefl _ h
      exact (hm.common i r hie he.hi hr).symm.le.trans (hd hl r h)
    omega
  have hs := six_mass hu
  obtain ⟨_,⟨a,ha⟩,_⟩ := balanced v hp
  have hz : (poleOrder v (x a) : ℤ) = 0 := by unfold poleOrder;omega
  have hae : a = e := by
    by_contra hh
    have hh' := hu a hh
    omega
  subst a
  have hc := hd hl e (hz.trans_lt hn')
  have hf' : contact v t i e = 0 := le_antisymm (by omega) (ht.nonneg i e he.hi)
  have ht' := hm.total_exception ht.symm (fun b hbe =>
    (hm.same b i hbe he.hi).trans ((ht.symm e i).trans hf'))
  omega

end Septic.Parameters
