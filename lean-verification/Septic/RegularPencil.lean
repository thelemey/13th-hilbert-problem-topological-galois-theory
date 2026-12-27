import Septic.SampleJacobians
import Septic.ResidualPoint

/-! Записка 47. Условия общего положения в терминах исходных
матриц пучка, без упоминания вычетов и контрольного примера. -/
namespace Septic.Diagram
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M} {U W : Form M} {z : Row M}

structure RegularPencil (x T : Label → M) (U W : Form M) (z : Row M) : Prop where
  rank : (inputBlock x T).det ≠ 0
  left : Fits x T 1 0 U
  right : Fits x T 0 1 W
  lead : determinant W ≠ 0
  distinct : Function.Injective z
  branches : ∀ r, determinant (member U W r) = 0 ↔ ∃ i, z i = r
  charts : ∀ i, GoodChart (member U W (z i)) ∧ GoodChart (transpose (member U W (z i)))
  values : ∀ i l n, l ≠ n → separatesPair (member U W (z i)) (T l) (T n) ≠ 0
  resultant : baseResultant U W ≠ 0
  minor : residualNormal U W 0 ≠ 0
  eighth : ∀ i, residualX U W ≠ x i
  denominators : ∀ i, jDen (familyQ U W z i) ≠ 0 ∧
    muDen (familyQ U W z i) (residualX U W) ≠ 0
  j_injective : Function.Injective (familyJ U W z)

theorem RegularPencil.reorder (e : Equiv.Perm Label)
    (h : RegularPencil (x ∘ e) (T ∘ e) U W z) : RegularPencil x T U W z := by
  refine ⟨?_,⟨h.left.first,h.left.second,?_⟩,⟨h.right.first,h.right.second,?_⟩,
    h.lead,h.distinct,h.branches,h.charts,?_,h.resultant,h.minor,?_,h.denominators,h.j_injective⟩
  · intro hn
    apply h.rank
    have he : inputBlock (x ∘ e) (T ∘ e) = (inputBlock x T).submatrix e id := by
      ext i l; rfl
    rw [he,Matrix.det_permute,hn,mul_zero]
  · intro i
    simpa using h.left.points (e.symm i)
  · intro i
    simpa using h.right.points (e.symm i)
  · intro i l n hl
    simpa using h.values i (e.symm l) (e.symm n) (e.symm.injective.ne hl)
  · intro i
    simpa using h.eighth (e.symm i)

theorem RegularPencil.residual (h : RegularPencil x T U W z) (hx : RootLabels a b c x) :
    ∀ r s, (∀ i, r ≠ x i) →
      (atPair U r s = 0 ∧ atPair W r s = 0 ↔ r = residualX U W ∧ s = residualY U W) := by
  intro r s hr
  refine ⟨fun g => residual_only hx h.left h.right h.resultant h.minor hr g.1 g.2,?_⟩
  rintro ⟨rfl,rfl⟩
  exact residual_pair hx h.left h.right h.resultant h.minor

end Septic.Diagram

namespace Septic.Diagram.Sample
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M}
    {U W : Form M} {z : Row M}

theorem BranchesAt.regular (h : BranchesAt V j d U W z) (hp : PencilAt V j d x T U W)
    (hs : AtSample V j a b c x T) (hd : Directions d a b c T) (hx : RootLabels a b c x) :
    RegularPencil x T U W z := by
  refine ⟨hp.block,hp.left,hp.right,h.lead,h.distinct,h.exhaust,?_,?_,
    (hp.left_data.base hp.right_data).ne_zero resultant_lead,?_,?_,h.good hp,h.j_distinct hp⟩
  · exact fun i => ⟨((h.member_data hp i).chart_data (s_chart i)).1,
      ((h.member_data hp i).transposed.chart_data (r_chart i)).1⟩
  · exact fun i l n hn => (h.member_data hp i).separates (hs.target_jets hd l)
      (hs.target_jets hd n) (distinct_values i l n hn)
  · have l := hp.left_data.transposed.at_quad hp.residual
    have r := hp.right_data.transposed.at_quad hp.residual
    exact (((l 1).mul (r 2)).sub ((l 2).mul (r 1))).ne_zero eighth_minor
  · intro i he
    exact eighth_separate i (j.injective
      (hp.residual.scalar.unique (he.symm ▸ (hs.root_jets hd hx i).scalar)))

end Septic.Diagram.Sample
