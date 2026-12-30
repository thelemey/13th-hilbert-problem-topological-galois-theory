import Septic.PriceMovingEigen
import Septic.PriceLinearFive

/-! Записка 58. §7. Четыре различных собственных значения при нетривиальном действии A₅ внутри S₅. -/
namespace Septic.Price
open Equiv Module Module.End
open scoped Classical
variable {k G V : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {f : G →* Module.End k V} {s t : G} {n : ℕ} {u : k} {v : V}

theorem prime_weights [Fact n.Prime] (hs : orderOf s = n)
    (hc : ∀ i : Fin (n-1), ∃ t, s*t = t*s^(i.val+1))
    (hf : f s ≠ 1) : n-1 ≤ finrank k V := by
  have hp := (Fact.out : n.Prime).pos
  have hh : (f s)^n = 1 := by rw [← map_pow,← hs,pow_orderOf_eq_one,map_one]
  obtain ⟨u,hu,v,hv⟩ := moving_eigen _ hp hh hf
  have he : orderOf u = n :=
    orderOf_eq_prime (eigen_power hv (by rw [← hs,pow_orderOf_eq_one])) hu
  let μ (i : Fin (n-1)) := u^(i.val+1)
  have hi : Function.Injective μ := by
    intro i j h
    have h₀ : i.val+1 ∈ Set.Iio (orderOf u) := by rw [Set.mem_Iio,he];omega
    have h₁ : j.val+1 ∈ Set.Iio (orderOf u) := by rw [Set.mem_Iio,he];omega
    exact Fin.ext (Nat.succ.inj (pow_injOn_Iio_orderOf h₀ h₁ h))
  choose t ht using hc
  have hl := (f s).eigenvectors_linearIndependent' μ hi (fun i => f (t i) v)
    (fun i => eigen_shift hv (ht i))
  simpa only [Fintype.card_fin] using hl.fintype_card_le_finrank

open Equiv.Perm

theorem five_conjugates {s : Perm (Fin 5)} (hs : orderOf s = 5)
    (i : Fin (5-1)) : ∃ t, s*t = t*s^(i.val+1) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ht : orderOf (s^(i.val+1)) = 5 := by
    apply orderOf_eq_prime
    · have h₀ := pow_orderOf_eq_one s
      rw [hs] at h₀
      rw [pow_right_comm,h₀,one_pow]
    intro he
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [hs] at hd
    omega
  have ha : s.IsCycle := isCycle_of_prime_order'' (by decide) hs
  have hb : (s^(i.val+1)).IsCycle := isCycle_of_prime_order'' (by decide) ht
  obtain ⟨t,h⟩ := isConj_iff.mp (hb.isConj ha (by rw [← ha.orderOf,← hb.orderOf,hs,ht]))
  exact ⟨t,(mul_inv_eq_iff_eq_mul.mp h).symm⟩

theorem small_five (f : Perm (Fin 5) →* Module.End k V) (hd : finrank k V ≤ 3) :
    f.comp (alternatingGroup (Fin 5)).subtype = 1 := by
  let A := alternatingGroup (Fin 5)
  let r := f.comp A.subtype
  have hc : Nat.card A = 60 := by rw [nat_card_alternatingGroup,Nat.card_fin];decide
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨s,hs⟩ := exists_prime_orderOf_dvd_card' 5 (show 5 ∣ Nat.card A by rw [hc];decide)
  rcases r.normal_ker.eq_bot_or_eq_top with h|h
  · have hi := (MonoidHom.ker_eq_bot_iff r).mp h
    have hn : f s.val ≠ 1 := by
      intro he
      have hh : s = 1 := hi (he.trans (map_one r).symm)
      rw [hh,orderOf_one] at hs
      omega
    have ho := (Subgroup.orderOf_coe s).trans hs
    have := prime_weights ho (five_conjugates ho) hn
    omega
  exact MonoidHom.ker_eq_top_iff.mp h

end Septic.Price
