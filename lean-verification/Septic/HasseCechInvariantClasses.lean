import Septic.HasseCechRepresentation

/-! Записка 55. §3. Пространство H¹(ℒᵣ) как подпространство S₇-инвариантных классов с Фробениусом. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Cech
open Wedges
open Pic Ninety IntermediateField Polynomial
open scoped LaurentPolynomial
open scoped IntermediateField WithZero
variable {M : Type} [Field M] [Algebra k M] {t : M} {z : Label → M}
    {w : Place k M} {a : k} [CharP k 17] [CharP M 17]
    (m : Cover k t z) {x : Exterior M four}
variable (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M)) (hσ : ∀ g i, σ g (z i) = z (g i))
open scoped Charts
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000

variable [IsAlgClosed k]

noncomputable def inclusion (four : Bool) : H1 k four →ₗ[k] (vectors k t four).Coh :=
  (LinearMap.ker (read k four)).liftQ (vectorClass m σ hσ four)
    (fun p hp => (vector_zero m σ hσ p).mpr hp)

theorem incl_cls (p : Chains k four) :
    inclusion m σ hσ four (cls p) = (vectors k t four).classOf (toOverlap m σ hσ four p) := rfl

omit [CharP k 17] [IsAlgClosed k] in
theorem cls_surj : Function.Surjective (cls (k:=k) (four:=four)) :=
  (LinearMap.ker (read k four)).mkQ_surjective

theorem incl_injective (four : Bool) : Function.Injective (inclusion m σ hσ four) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro q hq
  obtain ⟨p,rfl⟩ := cls_surj q
  exact (class_zero p).mpr ((vector_zero m σ hσ p).mp hq)

theorem incl_fixed (q : H1 k four) : (sym m σ hσ four).fixed (inclusion m σ hσ four q) := by
  obtain ⟨p,rfl⟩ := cls_surj q
  intro g
  rw [incl_cls,Symmetry.on_mk]
  exact congrArg (vectors k t four).classOf (Subtype.ext ((sections_overlap m σ hσ p).1 g))

theorem incl_range (q : (vectors k t four).Coh) :
    q ∈ LinearMap.range (inclusion m σ hσ four) ↔ (sym m σ hσ four).fixed q := by
  constructor
  · rintro ⟨p,rfl⟩
    exact incl_fixed m σ hσ p
  intro h
  obtain ⟨y,hy,rfl⟩ := (sym m σ hσ four).fixed_lift h
  obtain ⟨p,hp,_⟩ := overlap_sections m σ hσ ((on_overlap_vectors σ).mpr ⟨hy,y.property⟩)
  exact ⟨cls p,congrArg (vectors k t four).classOf (Subtype.ext hp)⟩

theorem incl_phi (q : H1 k four) :
    inclusion m σ hσ four (inducedFrob k four q) =
      (phi_respects k t four).coh (inclusion m σ hσ four q) := by
  obtain ⟨p,rfl⟩ := cls_surj q
  rw [induced_class,incl_cls,incl_cls,Charts.Respects.on_class]
  exact congrArg (vectors k t four).classOf (Subtype.ext (rise_sections m p))


end Cech

end Septic.HasseWitt
