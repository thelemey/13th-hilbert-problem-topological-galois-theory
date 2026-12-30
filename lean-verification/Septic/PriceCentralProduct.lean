import Septic.PriceTwoTimesFive
import Septic.PriceInvolution

/-! Записка 58. §5. Разложение подгруппы порядка 120 с центральной инволюцией. -/
namespace Septic.Price
open Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)}

private theorem complement_fixed (s : Set Label) (p : splitPerms s)
    (hp : ∀ i ∉ s, p.val i = i) : ((splitEquiv s).symm p).2 = 1 := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (splitEquiv s).surjective p
  rw [MulEquiv.symm_apply_apply]
  apply Perm.ext
  intro x
  apply Subtype.ext
  have he : u.subtypeCongr v x.val = x.val := hp x.val x.property
  rw [Perm.subtypeCongr.right_apply u v x.property] at he
  exact he

theorem central_product {t : H} (hc : Nat.card H = 120) (ht : orderOf t = 2)
    (hz : ∀ g : H, g*t = t*g) :
    Nonempty (H ≃* (Perm (Fin 2) × alternatingGroup (Fin 5))) := by
  obtain ⟨hs,hl⟩ := central_swap hc ((Subgroup.orderOf_coe t).trans ht)
    (fun g hg => congrArg (fun x : H => x.val) (hz ⟨g,hg⟩))
  let s : Set Label := t.val.support
  have hn : s.ncard = 2 := (Set.ncard_coe_finset _).trans (card_support_eq_two.mpr hs)
  let d : ↥(sᶜ) ≃ Fin 5 := Fintype.equivOfCardEq (by
    have hh := s.ncard_add_ncard_compl
    rw [Nat.card_fin] at hh
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    omega)
  let e : s ≃ Fin 2 := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hn])
  let u := Subgroup.inclusion (show H ≤ splitPerms s from hl)
  let E := (splitEquiv s).symm.trans (MulEquiv.prodCongr e.permCongrHom d.permCongrHom)
  let f := E.toMonoidHom.comp u
  have hi : Function.Injective f := E.injective.comp (Subgroup.inclusion_injective hl)
  have ht' : t ≠ 1 := fun h => (by decide : 2 ≠ 1) (ht.symm.trans (orderOf_eq_one_iff.mpr h))
  apply two_times_five (f:=f) hc (by rw [Nat.card_perm,Nat.card_fin];decide) hi ht'
  let q := (splitEquiv s).symm (u t)
  have hv : q.2 = 1 := complement_fixed s (u t) (fun _ hx => notMem_support.mp hx)
  change d.permCongrHom q.2 = 1
  rw [hv,map_one]

end Septic.Price
