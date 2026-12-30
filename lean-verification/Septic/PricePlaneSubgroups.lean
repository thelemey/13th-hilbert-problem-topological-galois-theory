import Septic.PricePlaneIcosaAction
import Septic.PriceBinaryGroup
import Septic.PriceSimplePlane
import Septic.PriceSixIndex
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! Записка 58. §§3–4. Индексы 6 и 15 в знакопеременных группах. -/
namespace Septic.Price
open Equiv Equiv.Perm
namespace Plane

theorem index_from_order {G H : Type} [Group G] [Group H] {f : H →* G}
    (hi : Function.Injective f) :
    f.range.index * Nat.card H = Nat.card G := by
  rw [Nat.card_congr (MonoidHom.ofInjective hi).toEquiv]
  exact f.range.index_mul_card

theorem icosa_index :
    ∃ f : Icosa.A →* alternatingGroup (Fin 6), Function.Injective f ∧ f.range.index = 6 := by
  let e : Fin 5 ↪ Fin 6 := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
  let φ := (viaEmbeddingHom e).comp (alternatingGroup (Fin 5)).subtype
  have hi : Function.Injective φ := (viaEmbeddingHom_injective _).comp
    (alternatingGroup (Fin 5)).subtype_injective
  let u := MonoidHom.ofInjective hi
  letI : IsSimpleGroup φ.range := u.symm.isSimpleGroup
  have hc : Nat.card φ.range = 60 := (Nat.card_congr u.toEquiv).symm.trans Icosa.order
  have ha := simple_cosets (alternatingGroup (Fin 6)) φ.range (by
    rw [alternatingGroup.index_eq_two,hc];decide)
  let f := φ.codRestrict (alternatingGroup (Fin 6)) (fun g => ha ⟨g,rfl⟩)
  have hf : Function.Injective f := fun _ _ h => hi (congrArg Subtype.val h)
  refine ⟨f,hf,?_⟩
  have he := index_from_order hf
  change f.range.index * Nat.card Icosa.A = _ at he
  rw [Icosa.order,nat_card_alternatingGroup,Nat.card_fin] at he
  change f.range.index * 60 = 360 at he
  omega

theorem fano_simple : IsSimpleGroup Binary.J := by
  obtain ⟨_,hi,_⟩ := Binary.embedding
  exact simple_plane_of_embedding hi Binary.size

theorem fano_index :
    ∃ f : Binary.J →* alternatingGroup (Fin 7), Function.Injective f ∧ f.range.index = 15 := by
  obtain ⟨φ,hi,ha⟩ := Binary.embedding
  let f := φ.codRestrict (alternatingGroup (Fin 7)) ha
  have hf : Function.Injective f := fun _ _ h => hi (congrArg Subtype.val h)
  refine ⟨f,hf,?_⟩
  have he := index_from_order hf
  rw [Binary.size,nat_card_alternatingGroup,Nat.card_fin] at he
  change f.range.index * 168 = 2520 at he
  omega

end Plane

end Septic.Price
