import Septic.PricePrimeSwap

/-! Записка 58. §6. Координата из полного цикла и сопряжение в заданной точке. -/
namespace Septic.Price
open Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)}

theorem seven_cycle_reaches {p : Perm Label} (hp : orderOf p = 7) (a b : Label) :
    ∃ n : ℕ, (p^n) a = b := by
  have hc : p.IsCycle := isCycle_of_prime_order'' (by decide) hp
  have hf : p.support = Finset.univ := Finset.eq_univ_of_card p.support
    (hc.orderOf.symm.trans hp)
  have hn (x : Label) : p x ≠ x := mem_support.mp (by rw [hf];exact Finset.mem_univ _)
  exact hc.exists_pow_eq (hn a) (hn b)

theorem transitive_of_seven (hd : 7 ∣ Nat.card H) : IsPretransitive H Label := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨p,hp⟩ := exists_prime_orderOf_dvd_card' 7 hd
  refine ⟨fun a b => ?_⟩
  obtain ⟨m,hm⟩ := seven_cycle_reaches ((Subgroup.orderOf_coe p).trans hp) a b
  exact ⟨p^m,by change (↑(p^m) : Perm Label) a = b;rw [Subgroup.coe_pow,hm]⟩

theorem conjugator_unique {p g h : Perm Label} (hp : orderOf p = 7)
    (hz : g 0 = h 0) (hc : MulAut.conj g p = MulAut.conj h p) : g = h := by
  apply Perm.ext
  intro i
  obtain ⟨m,rfl⟩ := seven_cycle_reaches hp 0 i
  have he (f : Perm Label) : ((MulAut.conj f p)^m) (f 0) = f ((p^m) 0) := by
    rw [← map_pow,MulAut.conj_apply,Perm.mul_apply,Perm.mul_apply,inv_apply_self]
  rw [← he g,← he h,hc,hz]

theorem conjugator_exists {p q : Perm Label} (hp : orderOf p = 7) (hq : orderOf q = 7)
    (a : Label) : ∃ g : Perm Label, g 0 = a ∧ MulAut.conj g p = q := by
  have hc : p.IsCycle := isCycle_of_prime_order'' (by decide) hp
  have hd : q.IsCycle := isCycle_of_prime_order'' (by decide) hq
  obtain ⟨f,hf⟩ := isConj_iff.mp (hc.isConj hd (by rw [← hc.orderOf,← hd.orderOf,hp,hq]))
  obtain ⟨m,hm⟩ := seven_cycle_reaches hq (f 0) a
  refine ⟨q^m*f,by rw [Perm.mul_apply,hm],?_⟩
  rw [map_mul,MulAut.mul_apply,show MulAut.conj f p = q from hf,MulAut.conj_apply,
    (Commute.pow_left (Commute.refl q) m).eq,mul_inv_cancel_right]

end Septic.Price
