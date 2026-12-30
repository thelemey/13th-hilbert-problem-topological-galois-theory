import Septic.PriceRemaining

/-! Записка 58. §7. Все численные ограничения для групп на семи буквах. -/
namespace Septic.Price
open Equiv Monoid
open scoped Classical
variable {G : Type} [Group G] {m : ℕ}

theorem seven_restriction (H : Subgroup (Perm Label)) (hp : 0 < m)
    (hl : 42*m < Nat.card H) (hd : Nat.card H ∣ m*exponent H) : Remaining H m := by
  by_cases hb : Nat.card H ≤ 120
  · exact .small hb (by omega) (by omega)
  rcases large_seven (lt_of_not_ge hb) with
    ⟨hc,ht⟩|⟨hc,ht⟩|⟨hc,⟨e⟩⟩|⟨hc,⟨e⟩⟩|⟨hc,⟨e⟩⟩|⟨hc,_⟩|⟨hc,⟨e⟩⟩
  · let e : H ≃* Perm Label := (MulEquiv.subgroupCongr ht).trans Subgroup.topEquiv
    rw [hc,exponent_eq_of_mulEquiv e,exp_s7] at hd
    exact .symSeven e (by omega) (by omega)
  · let e : H ≃* A7 := MulEquiv.subgroupCongr ht
    rw [hc,exponent_eq_of_mulEquiv e,exp_a7] at hd
    exact .altSeven e (by omega) (by omega)
  · rw [hc,exponent_eq_of_mulEquiv e,exp_s6] at hd
    exact .symSix e (by omega)
  · rw [hc,exponent_eq_of_mulEquiv e,exp_a6] at hd
    exact .altSix e (by omega)
  · rw [hc,exponent_eq_of_mulEquiv e,exp_pair] at hd
    exact .pair e (by omega)
  · have he := hd.trans (Nat.mul_dvd_mul_left m (exp_168 hc))
    rw [hc] at he
    exact .plane hc (by omega)
  rw [hc,exponent_eq_of_mulEquiv e,exp_triple] at hd
  omega

theorem restrictions {n c : ℕ} (hn : (n = 6 ∧ c = 30) ∨ (n = 7 ∧ c = 42))
    {f : G →* Perm (Fin n)} (hf : Function.Injective f)
    (hp : 0 < m) (hl : c*m < Nat.card G) (hd : Nat.card G ∣ m*exponent G) :
    Remaining G m := by
  let e := MonoidHom.ofInjective hf
  rw [Nat.card_congr e.toEquiv] at hl hd
  rw [exponent_eq_of_mulEquiv e] at hd
  apply Remaining.pull e
  rcases hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact six_restriction f.range hp hl hd
  exact seven_restriction f.range hp hl hd

end Septic.Price
