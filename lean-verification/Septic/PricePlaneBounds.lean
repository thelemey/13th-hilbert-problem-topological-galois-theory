import Septic.PricePlaneSubgroups
import Septic.PricePlaneRealization

/-! Записка 58. §§3–4. Сечения степени два и четыре для любого точного действия. -/
namespace Septic.Price
open Cost Torus Descent Module IntermediateField Equiv
namespace Plane
variable {k M P G : Type} [Field k] [Field M] [Field P] [Algebra k M] [Algebra k P]
    [IsAlgClosed k] [CharZero k] [CharZero M] [IsAlgClosed M] [Group G] [Finite G]
    {ρ : G →* (P ≃ₐ[k] P)} {n : ℕ} {x : Fin n → P}

theorem conic_upper {f : Icosa.A →* G} (j : P →ₐ[k] M)
    (hu : Function.Injective ρ) (hf : Function.Injective f) :
    price ρ j 1 ≤ f.range.index * 2 := by
  obtain ⟨t,ht⟩ := root_exists (k:=k) Icosa.rel
  obtain ⟨S,hS,hv⟩ := Icosa.realize (M:=M) ht
  exact upper j hu hf (by decide : 0 < 1) (by rw [Icosa.order];decide) hS hv

theorem quartic_upper {f : Binary.J →* G} (j : P →ₐ[k] M)
    (hu : Function.Injective ρ) (hf : Function.Injective f) :
    price ρ j 1 ≤ f.range.index * 4 := by
  letI : IsSimpleGroup Binary.J := fano_simple
  obtain ⟨t,ht⟩ := root_exists (k:=k) Fano.rel
  obtain ⟨S,hS,hv⟩ := Fano.realize (M:=M) ht
  exact upper j hu hf (by decide : 0 < 2) (by rw [Binary.size];decide) hS hv

theorem conic_six {σ : Perm (Fin 6) →* (P ≃ₐ[k] P)}
    (j : P →ₐ[k] M) (hu : Function.Injective σ) : price σ j 1 ≤ 24 := by
  obtain ⟨f,hi,_⟩ := icosa_index
  have hh := (alternatingGroup (Fin 6)).subtype_injective.comp hi
  let g := (alternatingGroup (Fin 6)).subtype.comp f
  have hg : Function.Injective g := hh
  have hp := conic_upper j hu hg
  have he := index_from_order hg
  rw [Icosa.order,Nat.card_perm,Nat.card_fin] at he
  change g.range.index * 60 = 720 at he
  omega

theorem quartic_seven {σ : Perm (Fin 7) →* (P ≃ₐ[k] P)}
    (j : P →ₐ[k] M) (hu : Function.Injective σ) : price σ j 1 ≤ 120 := by
  obtain ⟨f,hi,_⟩ := Binary.embedding
  have hp := quartic_upper j hu hi
  have he := index_from_order hi
  change f.range.index * Nat.card Binary.J = Nat.card (Perm (Fin 7)) at he
  rw [Binary.size,Nat.card_perm,Nat.card_fin] at he
  change f.range.index * 168 = 5040 at he
  omega

end Plane

end Septic.Price
