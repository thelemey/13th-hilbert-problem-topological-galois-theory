import Septic.DiagramParameters
import Septic.AlgebraicTransport

/-! Записка 47. Семь параметров выбранной ветви составляют
базис трансцендентности, поскольку над ними алгебраичны все Tᵢ. -/
namespace Septic.Diagram
open IntermediateField
open scoped IntermediateField
variable {E M : Type} [Field E] [Field M] [Algebra E M]
    {A B U W : Form M} {x T : Label → M} {z : Row M}

theorem quad_algebraic {D : IntermediateField E M} {u : M} {w : Row M}
    (hm : ∀ i, w i ∈ D) (hne : w 0 ≠ 0 ∨ w 1 ≠ 0) (he : quad w u = 0) :
    IsAlgebraic D u := by
  let v (i) : D := ⟨w i,hm i⟩
  let P : Polynomial D := Polynomial.C (v 0) + Polynomial.C (v 1)*Polynomial.X +
    Polynomial.C (v 2)*Polynomial.X^2
  refine ⟨P,?_,?_⟩
  · intro hp
    have ha := congrArg (fun p : Polynomial D => p.coeff 0) hp
    have hb := congrArg (fun p : Polynomial D => p.coeff 1) hp
    simp [P,Polynomial.coeff_X_pow] at ha hb
    exact hne.elim (fun h => h (congrArg D.val ha)) (fun h => h (congrArg D.val hb))
  · rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map]
    simpa [P,quad,v,Polynomial.map_add,Polynomial.map_mul] using he

theorem DiagramAt.basis (h : DiagramAt x T A)
    (hx : ∀ i, x i ∈ Set.range (algebraMap E M)) (ht : IsTranscendenceBasis E T) :
    IsTranscendenceBasis E (parameters A) := by
  let D := adjoin E (Set.range (parameters A))
  have hm (i) : parameters A i ∈ D := subset_adjoin E _ (Set.mem_range_self i)
  have hc (i l) : A i l ∈ D := by
    have h₀ (n) : A n 0 ∈ D := by
      fin_cases n
      · exact hm 0
      · exact hm 1
      · exact hm 2
    have h₁ (n) : A n 1 ∈ D := by
      fin_cases n
      · exact hm 3
      · exact hm 4
      · exact h.fixed.symm ▸ D.one_mem
    fin_cases l
    · exact h₀ i
    · exact h₁ i
    · rw [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,h.last]
      exact D.neg_mem (D.add_mem (D.mul_mem (h₀ i) (hm 6)) (D.mul_mem (h₁ i) (hm 5)))
  have ha (i) : IsAlgebraic D (T i) := by
    obtain ⟨u,hu⟩ := hx i
    have hu' : x i ∈ D := hu ▸ D.algebraMap_mem u
    apply quad_algebraic _ (h.nontrivial (x i)) (h.pairs i)
    exact fun l => D.add_mem (D.add_mem (hc 0 l) (D.mul_mem (hc 1 l) hu'))
      (D.mul_mem (hc 2 l) (D.toSubfield.pow_mem hu' 2))
  letI : Algebra.IsAlgebraic (adjoin E (Set.range T)) M := ht.isAlgebraic_field
  have ha' : Algebra.IsAlgebraic D M := by
    refine ⟨fun y => algebraic_adjoin_of (fun e => algebraic_mem_of (D.algebraMap_mem e))
      ?_ (Algebra.IsAlgebraic.isAlgebraic (R := adjoin E (Set.range T)) y)⟩
    rintro _ ⟨i,rfl⟩
    exact ha i
  letI := IntermediateField.isAlgebraic_adjoin_iff_top.mp ha'
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite E _ ht.1.cardinalMk_le_trdeg

end Septic.Diagram
