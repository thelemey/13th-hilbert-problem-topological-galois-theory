import Septic.PriceIntransitive
import Septic.PriceSixIndex

/-! Записка 58. §6. Действие на дополнении неподвижной буквы. -/
namespace Septic.Price
open Equiv Equiv.Perm MulAction
open scoped Classical
variable {H : Subgroup (Perm Label)}

theorem on_six {a : Label} (hf : ∀ g : H, g • a = a) :
    ∃ f : H →* Perm (Fin 6), Function.Injective f := by
  let T := {x : Label // x ≠ a}
  have ht : Fintype.card T = 6 := by
    change Fintype.card {x : Label // ¬ x = a} = 6
    rw [Fintype.card_subtype_compl (· = a),Fintype.card_subtype_eq,Fintype.card_fin]
  let e : T ≃ Fin 6 := Fintype.equivOfCardEq (by rw [ht,Fintype.card_fin])
  have hs (g : H) (x : Label) : x ≠ a ↔ g.val x ≠ a := by
    have hg : g.val a = a := hf g
    have he : g.val x = g.val a ↔ x = a := g.val.injective.eq_iff
    rw [hg] at he
    exact not_congr he.symm
  let f : H →* Perm T := {
    toFun := fun g => subtypeEquiv g.val (hs g)
    map_one' := Perm.ext fun _ => Subtype.ext rfl
    map_mul' := fun _ _ => Perm.ext fun _ => Subtype.ext rfl }
  have hi : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    apply Perm.ext
    intro x
    by_cases hx : x = a
    · subst x
      exact (hf g).trans (hf h).symm
    exact congrArg (fun z : T => z.val) (Equiv.congr_fun he ⟨x,hx⟩)
  exact ⟨e.permCongrHom.toMonoidHom.comp f,e.permCongrHom.injective.comp hi⟩

theorem fixed_letter_cases {a : Label} (hf : ∀ g : H, g • a = a) (hh : 120 < Nat.card H) :
    (Nat.card H = 720 ∧ Nonempty (H ≃* Perm (Fin 6))) ∨
    (Nat.card H = 360 ∧ Nonempty (H ≃* alternatingGroup (Fin 6))) := by
  obtain ⟨f,hi⟩ := on_six hf
  let e := MonoidHom.ofInjective hi
  have he := Nat.card_congr e.toEquiv
  rcases large_six (Nat.card_fin 6) f.range (he ▸ hh) with ⟨ht,hc⟩|⟨ht,hc⟩
  · exact Or.inl ⟨he.trans hc,⟨(e.trans (MulEquiv.subgroupCongr ht)).trans Subgroup.topEquiv⟩⟩
  exact Or.inr ⟨he.trans hc,⟨e.trans (MulEquiv.subgroupCongr ht)⟩⟩

end Septic.Price
