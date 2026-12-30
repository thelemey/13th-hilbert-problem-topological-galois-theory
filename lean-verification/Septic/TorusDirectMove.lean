import Septic.TorusDirect
import Septic.TorusUpper

/-! Записка 57. §1. Любой спуск алгебры уравнения даёт одну операцию, сразу содержащую все корни. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n : ℕ} {x y : Fin n → Ω}
variable {K E F : IntermediateField k Ω} {r : ℕ} {u : List ℕ}
open scoped TensorProduct
variable {D : IntermediateField k E} {d : ℕ}

open Polynomial

theorem finite_generator {B : Type} [Field B] [Algebra B Ω] [CharZero B]
    {S : Set Ω} (hs : S.Finite) (ha : ∀ b ∈ S, IsAlgebraic B b) :
    ∃ z : Ω, IsAlgebraic B z ∧ B⟮z⟯ = adjoin B S := by
  let L := adjoin B S
  letI : Finite S := hs.to_subtype
  letI : FiniteDimensional B L := finiteDimensional_adjoin (fun b hb => (ha b hb).isIntegral)
  obtain ⟨z,hz⟩ := Field.exists_primitive_element B L
  refine ⟨z.val,(Algebra.IsAlgebraic.isAlgebraic (R:=B) z).algHom L.val,?_⟩
  have hh := adjoin_map B {z} L.val
  rw [hz,Set.image_singleton] at hh
  refine hh.symm.trans ?_
  ext t
  constructor
  · rintro ⟨w,_,rfl⟩
    exact w.property
  intro ht
  exact ⟨⟨t,ht⟩,trivial,rfl⟩

theorem finite_move [CharZero Ω] (D : IntermediateField k E)
    (ht : Algebra.trdeg k D ≤ d) {S : Set Ω} (hs : S.Finite) (ha : ∀ b ∈ S, IsAlgebraic D b) :
    ∃ F, Move E F d ∧ ∀ z ∈ adjoin E S, z ∈ F := by
  letI : CharZero E := inferInstance
  letI : CharZero D := inferInstance
  obtain ⟨z,hz,he⟩ := finite_generator hs ha
  let F := E ⊔ k⟮(z : Ω)⟯
  have hm : Move E F d := by
    refine ⟨lift D,lift_le D,?_,z,(algebraic_lift D z).mpr hz,rfl⟩
    · rwa [← (liftAlgEquiv D).trdeg_eq]
  have hz' : z ∈ F := (show k⟮(z:Ω)⟯ ≤ F from le_sup_right) (mem_adjoin_simple_self _ _)
  have hl : ∀ a ∈ adjoin D S, a ∈ F := by
    rw [← he]
    intro a h
    induction h using adjoin_induction with
    | mem a h => rw [Set.mem_singleton_iff.mp h];exact hz'
    | algebraMap a => exact hm.le a.val.property
    | add a b _ _ h g => exact add_mem h g
    | mul a b _ _ h g => exact mul_mem h g
    | inv a _ h => exact inv_mem h
  refine ⟨F,hm,fun a h => ?_⟩
  induction h using adjoin_induction with
  | mem a h => exact hl _ (subset_adjoin D _ h)
  | algebraMap a => exact hm.le a.property
  | add a b _ _ h g => exact add_mem h g
  | mul a b _ _ h g => exact mul_mem h g
  | inv a _ h => exact inv_mem h

theorem Direct.move [CharZero Ω] {p : Polynomial E} (h : Direct E p d)
    {ι : Type} [Finite ι] {z : ι → Ω} (hz : ∀ i, aeval (z i) p = 0) :
    ∃ F, Move E F d ∧ ∀ i, z i ∈ F := by
  obtain ⟨D,ht,R,_,_,_,⟨e⟩⟩ := h
  let f (i) := (AdjoinRoot.liftHom p (z i) (hz i)).comp e.toAlgHom
  obtain ⟨S,hs,ha,hm⟩ := tensor_values f (e.symm (AdjoinRoot.root p))
  obtain ⟨F,hF,hg⟩ := finite_move D ht hs ha
  refine ⟨F,hF,fun i => ?_⟩
  have hi := hg _ (hm i)
  simpa only [f,AlgHom.comp_apply,AlgEquiv.coe_algHom,AlgEquiv.apply_symm_apply,
    AdjoinRoot.liftHom_root] using hi

theorem Direct.split [CharZero Ω] {p : Polynomial E} (h : Direct E p d)
    {ι : Type} [Fintype ι] {z : ι → Ω}
    (hp : p.map (algebraMap E Ω) = pointsPolynomial univ z) :
    ∃ F, Move E F d ∧ ∀ i, z i ∈ F := by
  refine h.move (fun i => ?_)
  rw [aeval_def,eval₂_eq_eval_map,hp,pointsPolynomial,eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp)

end Septic.Torus
