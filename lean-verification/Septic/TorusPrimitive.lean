import Septic.TorusGroup
import Septic.TorusSplitting

/-! Записка 57. §2. Простая транзитивность и порождение всего мультиквадратичного расширения любым корнем. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}

open Module
theorem primitive_of_shift [FiniteDimensional k Ω] [IsGalois k Ω]
    (π : Signs n ≃* (Ω ≃ₐ[k] Ω)) (hπ : ∀ a i, π a (y i) = signed (a.toAdd i) (y i))
    (hi : Function.Injective (wave y)) (e : Bits n) : k⟮wave y e⟯ = ⊤ := by
  have hh : fixingSubgroup k⟮wave y e⟯ = ⊥ := by
    refine eq_bot_iff.mpr fun σ hσ => ?_
    obtain ⟨a,rfl⟩ := π.surjective σ
    have hf := (mem_fixingSubgroup_iff _ _).mp hσ _ (mem_adjoin_simple_self k _)
    have he := wave_shift (π a).toRingEquiv.toRingHom (a:=a.toAdd) (hπ a) e
    have hu : e + a.toAdd = e := hi (he.symm.trans hf)
    have ha : a = 1 := Multiplicative.toAdd.injective (add_left_cancel (hu.trans (add_zero e).symm))
    rw [ha,map_one]
    exact Subgroup.one_mem _
  rw [← IsGalois.fixedField_fixingSubgroup k⟮wave y e⟯,hh,fixedField_bot]

variable [CharZero Ω] (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i)

include hi hy

theorem degree : finrank (generated k x) (radicals k x y) = 2^n := by
  obtain ⟨hf,hg⟩ := radical_galois hi hy
  obtain ⟨π,_⟩ := radical_group hi hy
  rw [← IsGalois.card_aut_eq_finrank,← Nat.card_congr π.toEquiv]
  exact (Nat.card_congr (Multiplicative.toAdd : Signs n ≃ Bits n)).trans
    (Nat.card_eq_fintype_card.trans (bits_card n))

theorem primitive (e : Bits n) : (generated k x)⟮wave y e⟯ = radicals k x y := by
  let F := generated k x
  let L := radicals k x y
  let Y := inside F y
  have hw (a : Bits n) : L.val (wave Y a) = wave y a := wave_map L.val.toRingHom Y a
  have hu : Function.Injective (wave Y) := by
    intro a b he
    exact wave_injective hi hy (by rw [← hw,← hw,he])
  obtain ⟨hf,hg⟩ := radical_galois hi hy
  obtain ⟨π,hπ⟩ := radical_group hi hy
  have he := primitive_of_shift π hπ hu e
  have hh : (F⟮wave Y e⟯).map L.val = L := by
    rw [he]
    ext a
    exact ⟨fun h => by obtain ⟨b,_,rfl⟩ := h;exact b.property,
      fun h => ⟨⟨a,h⟩,trivial,rfl⟩⟩
  rw [adjoin_map,Set.image_singleton,hw] at hh
  exact hh

theorem transitive_free (a b : Bits n) :
    let F := generated k x
    let L := radicals k x y
    let Y := inside F y
    ∃! σ : L ≃ₐ[F] L, σ (wave Y a) = wave Y b := by
  intro F L Y
  obtain ⟨π,hπ⟩ := radical_group hi hy
  have hh (g : Signs n) : π g (wave Y a) = wave Y (a+g.toAdd) :=
    wave_shift (π g).toRingEquiv.toRingHom (a:=g.toAdd) (hπ g) a
  refine ⟨π (Multiplicative.ofAdd (b-a)),?_,?_⟩
  · refine (hh (Multiplicative.ofAdd (b-a))).trans ?_
    change wave Y (a+(b-a)) = _
    rw [add_comm,sub_add_cancel]
  intro σ hσ
  obtain ⟨g,rfl⟩ := π.surjective σ
  have hw (e : Bits n) : L.val (wave Y e) = wave y e := wave_map L.val.toRingHom Y e
  rw [hh] at hσ
  have ht := wave_injective hi hy (show wave y (a+g.toAdd) = wave y b by rw [← hw,← hw,hσ])
  apply congrArg π
  apply Multiplicative.toAdd.injective
  change g.toAdd = b-a
  rw [eq_sub_iff_add_eq,add_comm,ht]

end Septic.Torus
