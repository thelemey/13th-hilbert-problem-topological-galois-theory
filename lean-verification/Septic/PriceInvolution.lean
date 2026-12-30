import Septic.PriceSevenCases
import Mathlib.GroupTheory.Perm.Centralizer

/-! Записка 58. §5. Центральная инволюция в подгруппе порядка 120. -/
namespace Septic.Price
open Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)}

theorem involution_centralizer {t : Perm Label} (ht : orderOf t = 2) :
    (t.IsSwap ∧ Nat.card (Subgroup.centralizer {t}) = 240) ∨
    (¬ t.IsSwap ∧ Nat.card (Subgroup.centralizer {t}) = 48) := by
  obtain ⟨n,hn⟩ := cycleType_prime_order (σ:=t) (by rw [ht];decide)
  rw [ht] at hn
  have hh := t.support.card_le_univ
  rw [← sum_cycleType,hn,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin] at hh
  rw [isSwap_iff_cycleType,nat_card_centralizer,Fintype.card_fin,hn]
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl|rfl|rfl <;> decide +kernel

theorem central_swap {t : Perm Label} (hc : Nat.card H = 120) (ht : orderOf t = 2)
    (hz : ∀ g ∈ H, g*t = t*g) : t.IsSwap ∧ H ≤ splitPerms (t.support : Set Label) := by
  have hs : H ≤ Subgroup.centralizer {t} :=
    fun g hg => Subgroup.mem_centralizer_singleton_iff.mpr (hz g hg)
  have he := Subgroup.card_le_of_le hs
  rcases involution_centralizer ht with ⟨h,_⟩|⟨_,h⟩
  · exact ⟨h,fun g hg => mem_split.mpr fun x =>
      (mem_support_iff_of_commute (show Commute g t from hz g hg) x).symm⟩
  omega

end Septic.Price
