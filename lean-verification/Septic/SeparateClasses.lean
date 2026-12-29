import Septic.OddClassImage
import Septic.NoOddMap
import Septic.PairMovement

/-! Записка 49, §7. На слое каждой пары нет ненулевого
гомоморфизма между двумя группами точек по модулю постоянных,
коммутирующего с вложениями над полем пары. Обе ориентации
рассматриваются над одним и тем же полем констант. -/
namespace Septic.Deformation
open Twist IntermediateField
open scoped IntermediateField Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]
    [IsAlgClosed M] {p q : M} {F : IntermediateField k M}

def ClassSeparated (F : IntermediateField k M) (p q : M) : Prop :=
  ∀ (a b : F), (a:M) = p → (b:M) = q →
    ∀ f : Points (model a) M →+ VariationSpace (model b) M, ModMap f → f = 0

theorem no_class_map (hi : AlgebraicIndependent k ![p,q]) (hm : Algebra.trdeg k M = 3) :
    ClassSeparated (pairBase k p q) p q := by
  intro a b ha hb f h
  by_contra hn
  obtain ⟨_,hd,hf⟩ := pair_fiber hi hm
  have hp : Transcendental k p := hi.transcendental 0
  have h₀ : a ≠ 0 := by
    intro he
    have hu : p = 0 := ha.symm.trans (congrArg Subtype.val he)
    exact hp (hu.symm ▸ (isAlgebraic_zero : IsAlgebraic k (0:M)))
  have h₁ : a ≠ 1728 := by
    intro he
    have hu : p = 1728 := ha.symm.trans (congrArg Subtype.val he)
    exact hp (hu.symm ▸ (isAlgebraic_nat 1728 : IsAlgebraic k (1728:M)))
  have hq : Transcendental k q := hi.transcendental 1
  have h₂ : b ≠ 0 := by
    intro he
    have hu : q = 0 := hb.symm.trans (congrArg Subtype.val he)
    exact hq (hu.symm ▸ (isAlgebraic_zero : IsAlgebraic k (0:M)))
  have h₃ : b ≠ 1728 := by
    intro he
    have hu : q = 1728 := hb.symm.trans (congrArg Subtype.val he)
    exact hq (hu.symm ▸ (isAlgebraic_nat 1728 : IsAlgebraic k (1728:M)))
  obtain ⟨x,y,r,s,hx,hr,he,hg,hu,hv⟩ := h.general_image hd hf h₀ h₁ h₂ h₃ hn
  change OnModel (a:M) x y at he
  change OnModel (b:M) r s at hg
  rw [ha] at he
  rw [hb] at hg
  exact no_odd_map hi hm hx hr he hg hu hv

theorem class_separated_pair (hi : AlgebraicIndependent k ![p,q]) (hm : Algebra.trdeg k M = 3) :
    let F := pairBase k p q
    ClassSeparated F p q ∧ ClassSeparated F q p := by
  intro F
  refine ⟨no_class_map hi hm,?_⟩
  have he : F = pairBase k q p := by
    let B (A : IntermediateField k M) := (algebraicClosure A M).restrictScalars k
    exact congrArg B (show k⟮p,q⟯ = k⟮q,p⟯ by rw [Set.pair_comm p q])
  rw [he]
  have hi' : AlgebraicIndependent k ![q,p] := by
    have hh : ![q,p] = ![p,q] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext i; fin_cases i <;> simp
    rw [hh]
    exact hi.comp _ (Equiv.swap _ _).injective
  exact no_class_map hi' hm

end Septic.Deformation

namespace Septic.Diagram
open Deformation IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]
    [IsAlgClosed M] {x t : Label → M} {U W : Form M} {z : Row M} {D : IntermediateField k M}

theorem Prepared.class_separated (h : Prepared D x t U W z) (hm : Algebra.trdeg k M = 3)
    (i j : Fin 3) (hne : i ≠ j) :
    let p := familyJ U W z i
    let q := familyJ U W z j
    let F := pairBase k p q
    ClassSeparated F p q ∧ ClassSeparated F q p := by
  obtain ⟨_,hj⟩ := h.full
  exact class_separated_pair (pair_independent (hj.marked i j i hne)) hm

end Septic.Diagram
