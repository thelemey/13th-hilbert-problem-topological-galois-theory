import Septic.DoubleObstruction
import Septic.FiveCoordinates

/-! Записка 46. Алгебраическая зависимость двух параметров
квартики противоречила бы рангу шести меток. -/
namespace Septic
open Polynomial Finset IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {t x : Label → M}
    {a b : M} {i j l : Label} {A : Finset Label}

theorem double_algebraic {F : Type} [Field F] [Algebra F M]
    (ha : IsAlgebraic F a) (hb : IsAlgebraic F b)
    (hx : sevenPolynomial x = doubleFactor a * fourFactor a b) (l : Label) :
    IsAlgebraic F (x l) := by
  let D := algebraicClosure F M
  let u : D := ⟨a,mem_algebraicClosure_iff.mpr ha⟩
  let v : D := ⟨b,mem_algebraicClosure_iff.mpr hb⟩
  let P := doubleFactor u * fourFactor u v
  have hm : P.Monic := by
    exact (((monic_X_sub_C u).pow 2).mul (show (X-(1:D[X])).Monic by
      simpa using monic_X_sub_C (1:D))).mul (fourFactor_monic _ _)
  have he : P.map D.val.toRingHom = sevenPolynomial x := by
    rw [hx]
    simp [P,doubleFactor,fourFactor,map_ofNat,u,v]
  have hi : IsIntegral D (x l) := by
    refine ⟨P,hm,?_⟩
    change eval₂ D.val.toRingHom (x l) P = 0
    rw [← eval_map,he,sevenPolynomial,pointsPolynomial,eval_prod]
    exact prod_eq_zero (mem_univ l) (by simp)
  exact hi.trans_isAlgebraic F

theorem double_parameters
    (hr : ∀ D : IntermediateField k M, (∀ l, x l ∈ D) → 2 ≤ Algebra.trdeg k D)
    (hx : sevenPolynomial x = doubleFactor a * fourFactor a b) :
    AlgebraicIndependent k ![a,b] := by
  apply independent_pair_iff.mpr
  constructor
  · intro hb
    have hu : IsAlgebraic k⟮a⟯ b := by
      exact hb.tower_top k⟮a⟯
    exact one_parameter_impossible hr (double_algebraic
      (algebraic_mem_of (mem_adjoin_simple_self _ _)) hu hx)
  · intro hu
    exact one_parameter_impossible hr (double_algebraic hu
      (algebraic_mem_of (mem_adjoin_simple_self _ _)) hx)

end Septic
