import Septic.CurveIndexSurfaceAffineSolutions
import Septic.CostPlaneCount

/-! Записка 04. §7. Точное число решений общей системы трёх аффинных уравнений на конусе S*. -/
namespace Septic.CurveIndex
open Finset Matrix IntermediateField MvPolynomial
open scoped Classical Matrix
variable {k M : Type} [Field k] [Field M] [Algebra k M] {q : M}
    {A : Fin 7 × Option (Option (Fin 7)) → M} {V : Matrix (Fin 7) (Fin 7) M}
    {x : Fin 7 → M} {t : Fin 5 → M}
open Cost

theorem affine_count [CharZero k] [IsAlgClosed M] (hi : AlgebraicIndependent k A)
    (hv : IsUnit V.det) (hV : ∀ i j, V i j ∈ (⊥ : IntermediateField k M))
    (hq : q ∈ (⊥ : IntermediateField k M)) :
    Finite (affinePoints A V q) ∧ Nat.card (affinePoints A V q) = 24 := by
  let D := algebraicClosure k M
  letI : IsAlgClosed D := (algebraicClosure.isAlgClosure k M).isAlgClosed
  letI : CharZero D := charZero_of_injective_algebraMap (algebraMap k D).injective
  let e : Fin 4 ⊕ Fin 3 ≃ Fin 7 := finSumFinEquiv
  have hh : AlgebraicIndependent D (fiveColumns A V q) :=
    (five_independent hi hv hV hq).algebraicClosure
  obtain ⟨hf,hc⟩ := plane_count (m:=4) hh e (by decide)
  let f := affine_equiv hi hv q
  exact ⟨Finite.of_injective _ f.symm.injective,(Nat.card_congr f.symm).trans hc⟩

end Septic.CurveIndex
