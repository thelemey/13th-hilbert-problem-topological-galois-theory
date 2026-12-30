import Septic.QuarticMotionParameter
import Septic.QuarticMotionOutputResidues
import Septic.QuarticMotionInputRatios
import Septic.QuarticMotionDifferenceLimit

/-! Записка 62. §8. Один параметр на обоих полях теоремы 7. -/
namespace Septic.QuarticMotion
open Finset
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {r : k →+* Resid V} {c x y : M} {a b : k} {u v : Resid V}
variable {X : Label → M} {t : Label → k} {d : Label → Resid V}
variable {U W Z : M} {p : Fin 3 → k} {i j : Label}
open Polynomial Motions
variable {b' : Fin 3 → Resid V} {A B Z' : M} {D : Derivation k M M}
    {ρ : constants D →+* Resid V}
open IntermediateField
variable {F : IntermediateField k M} {σ : F →+* Resid V}

theorem index_one {σ : outputField k X U W Z →+* Resid V}
    (hu : Uniform σ (outputDifference X ![U,W,Z] 1)
      (adjoin (outputField k X U W Z) (coordinateSet X ![U,W,Z])))
    (hx : RootLabels A B Z' X) (hj : Jet r c (X i) (t i) (d i))
    (hi : d i ≠ 0) (he : u ≠ 0)
    (hy : Reduces V (c * (values X (quartic U W Z) 1 - values X (quartic U W Z) 0)) u) :
    let L := (septicField k A B Z' X).restrictScalars k
    let G := L ⊔ adjoin k (Set.range ![U,W,Z])
    Parameter V L (increment X t i) ∧ Parameter V G (increment X t i) := by
  intro L G
  have hc := (mul_ne_zero_iff.mp (hj.slope.ne_zero hi)).1
  have hr := hj.slope.div hy he
  rw [mul_div_mul_left _ _ hc,← difference_values] at hr
  have hm : increment X t i ∈ L := by
    dsimp only [L]
    rw [marked_field k hx]
    exact sub_mem (subset_adjoin k _ (Set.mem_range_self i))
      ((labelField k X).algebraMap_mem _)
  have hg : (adjoin (outputField k X U W Z) (coordinateSet X ![U,W,Z])).restrictScalars k =
      G := output_field k U W Z hx
  have hg' : increment X t i ∈ G := (show L ≤ G from le_sup_left) hm
  rw [← hg] at hg'
  have hp := (hu.replace (y:=increment X t i) hg' hr (div_ne_zero hi he)).parameter
  rw [hg] at hp
  exact ⟨hp.less le_sup_left hm,hp⟩

end Septic.QuarticMotion
