import Septic.WildAxisGroup
import Septic.HasseDescendConclusion

/-! Записка 56. §5. Сохранение полной группы септики и пересечение с полем разложения. -/
namespace Septic.Wild
open Equiv IntermediateField HasseWitt
open scoped Classical IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {a b c : Ω} {x : Label → Ω} (hi : AlgebraicIndependent K ![a,b,c])
    (hx : RootLabels a b c x) (ht : Algebra.trdeg K Ω = 3)

theorem fixes_join (σ : Ω ≃ₐ[K] Ω) {A D : IntermediateField K Ω}
    (hA : ∀ a : A, σ a.val = a.val) (hD : ∀ a : D, σ a.val = a.val)
    (u : ↥(A ⊔ D)) : σ u.val = u.val := by
  have hi : A ⊔ D = adjoin K ((A : Set Ω) ∪ (D : Set Ω)) := by
    rw [adjoin_union,adjoin_self,adjoin_self]
  have hu : u.val ∈ adjoin K ((A : Set Ω) ∪ (D : Set Ω)) := hi ▸ u.property
  refine adjoin_induction K (p:=fun z _ => σ z = z) ?_ σ.commutes ?_ ?_ ?_ hu
  · rintro z (h|h)
    · exact hA ⟨z,h⟩
    exact hD ⟨z,h⟩
  · intro p q _ _ hp hq
    rw [map_add,hp,hq]
  · intro p _ hp
    rw [map_inv₀,hp]
  · intro p q _ _ hp hq
    rw [map_mul,hp,hq]

variable [CharZero Ω] [IsAlgClosed Ω] {D : IntermediateField K Ω} (hd : D ≤ pairBase K a b)
include hi hx ht hd

theorem axis_realizes : Realizes (↥(orientedBase K a b c x ⊔ D)) x := by
  intro g
  obtain ⟨σ,hs,hm⟩ := axis_group hi hx ht g.property
  have he := (map_delta_perm σ g.val hm).trans (delta_even x g.property)
  let r := σ.restrictScalars K
  have hf (w : D) : r w.val = w.val := σ.commutes (⟨w.val,hd w.property⟩ : pairBase K a b)
  exact ⟨AlgEquiv.ofRingEquiv (f:=r.toRingEquiv) (fixes_join r (fix_oriented r hs he) hf),hm⟩

theorem axis_full :
    let B := orientedBase K a b c x
    let E := B ⊔ D
    let L := labelField E x
    E ⊓ (septicField K a b c x).restrictScalars K = B ∧
    ∃ π : A7 ≃* (L ≃ₐ[E] L), PermutesSeven π (labelIn E x) := by
  intro B E L
  obtain ⟨_,_,_,hr⟩ := over_coeff hx ((coeff_le_oriented K a b c x).trans (show B ≤ E from le_sup_left))
  have hm := restrict_realizes hr (axis_realizes hi hx ht hd)
  have he : delta x ∈ E := (show B ≤ E from le_sup_left) (delta_mem K a b c x)
  obtain ⟨π,hπ⟩ := signed_action hr.lift_K (labelIn_generate E x) hm
    ⟨⟨_,he⟩,Subtype.ext (delta_label E x).symm⟩
  exact ⟨descend_intersection L.val.toRingHom π hπ (fun _ => rfl)
    (fun z hz => ⟨⟨z,hz⟩,rfl⟩) hx le_sup_left,π,hπ⟩

end Septic.Wild
