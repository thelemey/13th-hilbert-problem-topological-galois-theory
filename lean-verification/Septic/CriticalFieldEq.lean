import Septic.CriticalEquiv

/-! Записка 50. После присоединения исходной семёрки поле критической пары совпадает с полем двойных отношений цели. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

theorem squared_map (σ : M ≃ₐ[D] M) (y : Label → M) :
    σ ∘ squared y = squared (σ ∘ y) := funext fun i => map_pow σ (y i) 2

theorem critical_conjugate [CharZero M] (σ : M ≃ₐ[D] M)
    (hx : ∀ i, x i ∈ D) (hi : Function.Injective x) (h : GraphEq x y B.a B.b B.c B.e) :
    SameCritical (conjugateFrame σ B) B ↔ ProjectivePair (squared y) (σ ∘ squared y) := by
  have he : σ ∘ x = x := fixed_marks σ hx
  have hh := conjugate_graph (B := B) σ h
  rw [he] at hh
  rw [squared_map]
  exact same_critical_iff (G := conjugateFrame σ B) (B := B) hi h hh

variable [CharZero k] [CharZero M] [IsAlgClosed M]

theorem critical_field_iff (hk : K ≤ D) (hx : ∀ i, x i ∈ D) (hi : Function.Injective x)
    (hj : Function.Injective (squared y)) (h : GraphEq x y B.a B.b B.c B.e) :
    coordinates K (branchQuad B) ≤ D ↔ crossField k (squared y) ≤ D := by
  constructor
  · intro hm
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    apply fixed_over
    intro σ
    obtain ⟨l,hl,he⟩ := coordinates_scale σ hm
    have hc : SameCritical (conjugateFrame σ B) B :=
      ⟨l,hl,fun j => (conjugate_quad σ B j).trans (he j)⟩
    have hp := (critical_conjugate (B := B) σ hx hi h).mp hc
    rw [← normalized_image,hp.normalized_eq]
  intro hm
  refine coordinates_le_of_scale hk (fun σ => ?_)
  obtain ⟨l,hl,he⟩ := (critical_conjugate (B := B) σ hx hi h).mpr (fixed_pair σ hj hm)
  exact ⟨l,hl,fun j => (conjugate_quad σ B j).symm.trans (he j)⟩

theorem critical_field_eq (hk : K ≤ E) (hx : ∀ i, x i ∈ E) (hi : Function.Injective x)
    (hj : Function.Injective (squared y)) (h : GraphEq x y B.a B.b B.c B.e) :
    E ⊔ coordinates K (branchQuad B) = E ⊔ crossField k (squared y) := by
  have hh (D : IntermediateField k M) (hle : E ≤ D) :=
    critical_field_iff (B := B) (hk.trans hle) (fun i => hle (hx i)) hi hj h
  exact le_antisymm (sup_le le_sup_left ((hh _ le_sup_left).mpr le_sup_right))
    (sup_le le_sup_left ((hh _ le_sup_left).mp le_sup_right))

end Septic.Descent
