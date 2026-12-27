import Septic.DiagramGenus

/-! Записка 47. Существование общей точки и род порождённого
ею поля. Вторая часть определения охватывает обе ветви над любым
трансцендентным значением первой координаты. -/
namespace Septic.Diagram
open Finset IntermediateField
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {s a b c : F} {v : Valuation M ℤᵐ⁰}
variable {A : Form F} {t : M}
open Polynomial

def GeneralPoint (A : Form F) (x t : M) : Prop :=
  Transcendental F x ∧ atPair (mapForm (algebraMap F M) A) x t = 0

def HasGenusOne (A : Form F) : Prop :=
  (∃ (M : Type) (_ : Field M) (_ : Algebra F M) (x t : M), GeneralPoint A x t) ∧
  ∀ (M : Type) [Field M] [Algebra F M] (x t : M), GeneralPoint A x t →
    let D := adjoin F ({x,t} : Set M)
    CurveField F D ∧ gapGenus F D = 1

theorem point_genus [CharZero F] [IsAlgClosed F] (hd : jDen (branchQuartic A) ≠ 0)
    (hp : GeneralPoint A x t) :
    let D := adjoin F ({x,t} : Set M)
    CurveField F D ∧ gapGenus F D = 1 := by
  intro D
  letI : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  let u : D := ⟨x,subset_adjoin F _ (by simp)⟩
  let v : D := ⟨t,subset_adjoin F _ (by simp)⟩
  have ht : Transcendental F u := fun h => hp.1 (h.algHom D.val)
  apply diagram_genus hd ht (t := v)
  · rw [pair_generates_iff]
    apply lift_injective D
    rw [lift_adjoin,lift_top,Set.image_insert_eq,Set.image_singleton]
  · apply D.val.injective
    have hh : mapForm D.val.toRingHom (mapForm (algebraMap F D) A) = mapForm (algebraMap F M) A :=
      by funext i j; exact D.val.commutes _
    rw [map_zero]
    change D.val.toRingHom (atPair _ _ _) = 0
    rw [← atPair_map,hh]
    exact hp.2

theorem has_genus_one [CharZero F] [IsAlgClosed F] (hd : jDen (branchQuartic A) ≠ 0) :
    HasGenusOne A := by
  refine ⟨?_,fun _ _ _ _ _ h => point_genus hd h⟩
  let K := FractionRing F[X]
  let N := AlgebraicClosure K
  let u := algebraMap K N (algebraMap F[X] K X)
  have ht : Transcendental F u :=
    (transcendental_algebraMap_iff (algebraMap K N).injective).mpr
      ((transcendental_algebraMap_iff (IsFractionRing.injective F[X] K)).mpr
        (Polynomial.transcendental_X F))
  obtain ⟨v,hv⟩ := generic_second hd ht
  exact ⟨N,inferInstance,inferInstance,u,v,ht,hv⟩

end Septic.Diagram
