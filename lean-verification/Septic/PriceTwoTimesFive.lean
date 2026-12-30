import Septic.PriceSevenCases

/-! Записка 58. §5. Подгруппа в прямом произведении, содержащая первый сомножитель. -/
namespace Septic.Price
open Equiv Equiv.Perm
open scoped Classical

theorem left_factor {A B : Type} [Group A] [Group B] {M : Subgroup (A × B)}
    (hl : ∀ a : A, (a,1) ∈ M) : Nonempty (M ≃* A × M.comap (MonoidHom.inr A B)) := by
  let J := M.comap (MonoidHom.inr A B)
  have he (a : A) (b : B) : (a,b) ∈ M ↔ b ∈ J := by
    change (a,b) ∈ M ↔ (1,b) ∈ M
    constructor
    · intro h
      simpa only [Prod.mk_mul_mk,inv_mul_cancel,one_mul] using M.mul_mem (hl a⁻¹) h
    intro h
    simpa only [Prod.mk_mul_mk,mul_one,one_mul] using M.mul_mem (hl a) h
  let e : M ≃* A × J := {
    toFun := fun x => (x.val.1,⟨x.val.2,(he _ _).mp x.property⟩)
    invFun := fun y => ⟨(y.1,y.2.val),(he _ _).mpr y.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }
  exact ⟨e⟩

theorem two_times_five {G A : Type} [Group G] [Group A] (hc : Nat.card G = 120)
    (ha : Nat.card A = 2) {f : G →* A × Perm (Fin 5)} (hf : Function.Injective f)
    {t : G} (ht : t ≠ 1) (hs : (f t).2 = 1) :
    Nonempty (G ≃* A × alternatingGroup (Fin 5)) := by
  let M := f.range
  have hn : (f t).1 ≠ 1 := by
    intro h
    exact ht (hf ((show f t = 1 from Prod.ext h hs).trans (map_one f).symm))
  have hl (a : A) : (a,(1 : Perm (Fin 5))) ∈ M := by
    obtain ⟨n,hn'⟩ := Subgroup.mem_zpowers_iff.mp
      (mem_zpowers_of_prime_card (g':=a) ha hn)
    have hm : ((f t).1,(1 : Perm (Fin 5))) ∈ M :=
      ⟨t,Prod.ext rfl hs⟩
    have hw := M.zpow_mem hm n
    change ((f t).1^n,(1 : Perm (Fin 5))^n) ∈ M at hw
    rwa [one_zpow,hn'] at hw
  obtain ⟨e⟩ := left_factor hl
  let J := M.comap (MonoidHom.inr A (Perm (Fin 5)))
  let d : G ≃* A × J := (MonoidHom.ofInjective hf).trans e
  have h := Nat.card_congr d.toEquiv
  rw [hc,Nat.card_prod,ha] at h
  have hj : Nat.card J = 60 := by omega
  have hi := J.index_mul_card
  rw [hj,Nat.card_perm,Nat.card_fin] at hi
  change J.index * 60 = 120 at hi
  have he : J = alternatingGroup (Fin 5) := eq_alternatingGroup_of_index_eq_two (by omega)
  exact ⟨d.trans (MulEquiv.prodCongr (MulEquiv.refl A) (MulEquiv.subgroupCongr he))⟩

end Septic.Price
