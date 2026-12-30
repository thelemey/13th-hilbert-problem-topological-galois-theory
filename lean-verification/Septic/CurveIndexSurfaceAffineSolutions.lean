import Septic.CurveIndexSurfaceAffinePlane
import Septic.CurveIndexSurfaceInverseData
import Septic.CostPlane

/-! Записка 04. §7. Биекция решений трёх аффинных уравнений с линейным сечением из записки 60. -/
namespace Septic.CurveIndex
open Finset Matrix IntermediateField MvPolynomial
open scoped Classical Matrix
variable {k M : Type} [Field k] [Field M] [Algebra k M] {q : M}
    {A : Fin 7 × Option (Option (Fin 7)) → M} {V : Matrix (Fin 7) (Fin 7) M}
    {x : Fin 7 → M} {t : Fin 5 → M}
open Cost

def affinePoints (A : Fin 7 × Option (Option (Fin 7)) → M)
    (V : Matrix (Fin 7) (Fin 7) M) (q : M) : Set (Fin 7 → M) :=
  {x | (∀ i : Fin 3, affineValue A V q x (i.castAdd 4) = 0) ∧ Moments 4 x}

theorem five_independent (hi : AlgebraicIndependent k A) (hv : IsUnit V.det)
    (hV : ∀ i j, V i j ∈ (⊥ : IntermediateField k M)) (hq : q ∈ (⊥ : IntermediateField k M)) :
    AlgebraicIndependent k (fiveColumns A V q) := by
  apply (inverse_data_independent hi hv hV hq).comp (fun p : Fin 7 × Fin 5 => (p.1,fiveSlots p.2))
  rintro ⟨i,l⟩ ⟨i',l'⟩ ha
  exact Prod.ext (congrArg (fun p : Fin 7 × Option (Option (Fin 7)) => p.1) ha)
    (slots_injective (congrArg (fun p : Fin 7 × Option (Option (Fin 7)) => p.2) ha))

theorem plane_inverse (A : Fin 7 × Option (Option (Fin 7)) → M)
    (V : Matrix (Fin 7) (Fin 7) M) (q : M) (ht : t 0 = 1) :
    plane (m:=4) (fiveColumns A V q) t = inverseValue A V q (fillFour t) :=
  funext (columns_value A V q ht)

noncomputable def affine_equiv (hi : AlgebraicIndependent k A) (hv : IsUnit V.det) (q : M) :
    PlanePoints (m:=4) (fiveColumns A V q) ≃ affinePoints A V q where
  toFun t := ⟨plane (m:=4) (fiveColumns A V q) t.val,by
    refine ⟨fun i => ?_,t.property.2⟩
    rw [plane_inverse _ _ _ t.property.1,affine_inverse hi hv,fillFour,Fin.addCases_left]⟩
  invFun x := ⟨readFour (affineValue A V q x.val),by
    refine ⟨by simp [readFour],?_⟩
    rw [plane_inverse _ _ _ (by simp [readFour]),fill_read x.property.1,inverse_affine hi hv]
    exact x.property.2⟩
  left_inv t := by
    apply Subtype.ext
    change readFour (affineValue A V q (plane (m:=4) (fiveColumns A V q) t.val)) = t.val
    rw [plane_inverse _ _ _ t.property.1,affine_inverse hi hv,read_fill t.property.1]
  right_inv x := by
    apply Subtype.ext
    change plane (m:=4) (fiveColumns A V q) (readFour (affineValue A V q x.val)) = x.val
    rw [plane_inverse _ _ _ (by simp [readFour]),fill_read x.property.1,inverse_affine hi hv]

end Septic.CurveIndex
