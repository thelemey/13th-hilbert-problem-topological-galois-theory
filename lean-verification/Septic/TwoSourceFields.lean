import Septic.PairFiber
import Septic.RankParameters

/-! Записка 50. Общее поле двух кривых имеет ранг не выше двух. При общем параметре хватает одного. -/
namespace Septic.Descent
open Finset
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

theorem line_parameter (hd : Algebra.trdeg k D = 1) :
    ∃ p ∈ D, Transcendental k p := by
  by_contra! h
  have hh : D ≤ (algebraicClosure k M) := fun x hx =>
    mem_algebraicClosure_iff.mpr (not_not.mp (h x hx))
  have hl := trdeg_le_of_injective (inclusion hh) (inclusion hh).injective
  rw [hd,trdeg_eq_zero] at hl
  norm_num at hl

theorem line_small (hd : Algebra.trdeg k D = 1) {p : M} (hp : p ∈ D)
    (ht : Transcendental k p) {E : IntermediateField k M}
    (he : algebraicClosure E M = ⊥) (hp' : p ∈ E) : D ≤ E := by
  let F := k⟮p⟯
  have hl : F ≤ D := adjoin_simple_le_iff.mpr hp
  have hl' : F ≤ E := adjoin_simple_le_iff.mpr hp'
  letI : Algebra F D := (inclusion hl).toAlgebra
  letI : Algebra F E := (inclusion hl').toAlgebra
  letI : IsScalarTower k F D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower F D M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FaithfulSMul F D :=
    (faithfulSMul_iff_algebraMap_injective F D).mpr (algebraMap F D).injective
  letI : Algebra.IsAlgebraic F D := by
    apply trdeg_eq_zero_iff.mp
    by_contra hh
    have hu := add_le_add (le_refl (Algebra.trdeg k F)) (Cardinal.one_le_iff_ne_zero.mpr hh)
    rw [trdeg_add_eq,hd,show Algebra.trdeg k F = 1 from trdeg_trans_simple ht] at hu
    norm_num at hu
  intro x hx
  have hu : IsAlgebraic F x :=
    (Algebra.IsAlgebraic.isAlgebraic (R := F) (⟨x,hx⟩ : D)).algHom
      (IsScalarTower.toAlgHom F D M)
  have hz := mem_algebraicClosure_iff.mpr (hu.tower_top E)
  rw [he] at hz
  obtain ⟨y,rfl⟩ := mem_bot.mp hz
  exact y.property

theorem two_sources (D E : IntermediateField k M) (hd : Algebra.trdeg k D = 1)
    (he : Algebra.trdeg k E = 1) :
    ∃ B : IntermediateField k M, D ≤ B ∧ E ≤ B ∧ Algebra.trdeg k B ≤ 2 := by
  obtain ⟨p,hp,ht⟩ := line_parameter hd
  obtain ⟨q,hq,hu⟩ := line_parameter he
  let F := k⟮p,q⟯
  let B := pairBase k p q
  have hb : algebraicClosure B M = ⊥ := algebraicClosure.algebraicClosure_eq_bot F M
  have hl : F ≤ B := fun x hx => (algebraicClosure F M).algebraMap_mem (⟨x,hx⟩ : F)
  refine ⟨B,line_small hd hp ht hb (hl (subset_adjoin k _ (by simp))),
    line_small he hq hu hb (hl (subset_adjoin k _ (by simp))),?_⟩
  have hh := trdeg_generators k ![p,q]
  rw [show Set.range ![p,q] = {p,q} by ext z; simp [or_comm,eq_comm]] at hh
  change Algebra.trdeg k (algebraicClosure F M) ≤ 2
  rw [Curve.closure_dimension]
  simpa [F] using hh

theorem shared_parameter (hd : Algebra.trdeg k D = 1) {E : IntermediateField k M}
    (he : Algebra.trdeg k E = 1) {p : M} (hp : p ∈ D) (hp' : p ∈ E)
    (ht : Transcendental k p) :
    ∃ B : IntermediateField k M, D ≤ B ∧ E ≤ B ∧ Algebra.trdeg k B = 1 := by
  let B := (algebraicClosure D M).restrictScalars k
  have hl : D ≤ B := fun x hx => (algebraicClosure D M).algebraMap_mem (⟨x,hx⟩ : D)
  exact ⟨B,hl,line_small he hp' ht (algebraicClosure.algebraicClosure_eq_bot D M) (hl hp),
    (Curve.closure_dimension k (C := D) (E := M)).trans hd⟩

end Septic.Descent
