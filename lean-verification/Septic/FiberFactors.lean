import Septic.FiberCycles
import Septic.ModelGenus

/-! Записка 49, §§4–7. Нижняя кривая и каждое из четырнадцати полей координат дают факторы группы классов. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation Density InvariantForm
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {A E : IntermediateField k M}
    {x t : Label → M} {U W : Form M} {z : Row M} {a b c : M}

open Pic

theorem coordinates_le {F : Type} [Field F] [Algebra F M]
    {ι : Type} {V : ι → WeierstrassCurve F} {X : Family V M}
    {C : IntermediateField F M} (h : pointField X ≤ C) (i : ι) :
    Pic.coordinates (X i) ≤ C := by
  rw [Pic.coordinates,adjoin_le_iff]
  exact Set.insert_subset (h (subset_adjoin F _ (Or.inl ⟨i,rfl⟩)))
    (Set.singleton_subset_iff.mpr (h (subset_adjoin F _ (Or.inr ⟨i,rfl⟩))))

variable [IsAlgClosed M] [CharZero k] [CharZero M] {D : IntermediateField k M}

set_option maxHeartbeats 850000 in
theorem Prepared.individual_factors (h : Prepared D x t U W z)
    (hx : RootLabels a b c x) (hm : Algebra.trdeg k M = 3)
    (hs : FiberEstimates D A h.regular hx) (i l : Fin 3) (hil : i ≠ l) :
    let F := pairBase k (familyJ U W z i) (familyJ U W z l)
    let B := adjoin F (D : Set M)
    let C := adjoin F (A : Set M)
    Factor (Pic0 F B) (Pic0 F C) ∧
    ∃ (p q : F) (P : Label → Points (model p) M) (Q : Label → Points (model q) M),
      IsBlock h.regular hx i p P ∧ IsBlock h.regular hx l q Q ∧
      Generates (fourteen P Q) ∧
      ∀ m, let T := Pic.coordinates (fourteen P Q m)
           T ≤ C ∧ CurveField F T ∧ gapGenus F T = 1 ∧ Factor (Pic0 F T) (Pic0 F C) := by
  intro F B C
  obtain ⟨hb,hc,hlt,_,_,_,p,q,P,Q,hP,hQ,hg,hk⟩ := hs i l hil
  letI : IsAlgClosed F := (algebraicClosure.isAlgClosure
    k⟮familyJ U W z i,familyJ U W z l⟯ M).isAlgClosed
  refine ⟨picard_factor hb hc (inclusion hlt.le),p,q,P,Q,hP,hQ,hg,?_⟩
  obtain ⟨_,hj⟩ := h.full
  have hi := pair_independent (hj.marked i l i hil)
  obtain ⟨_,ht,hf⟩ := pair_fiber hi hm
  obtain ⟨_,hp,hp',_⟩ := hP
  obtain ⟨_,hq,hq',_⟩ := hQ
  intro m
  have he := coordinates_le hk m
  refine ⟨he,?_⟩
  rcases m with j|j
  · have hm := orbit_moves hf hg (.inl j) (model_doubles ht hf hp hp').1
    exact coordinates_factor hp hp' (P := P j) hm hc he
  have hm := orbit_moves hf hg (.inr j) (model_doubles ht hf hq hq').1
  exact coordinates_factor hq hq' (P := Q j) hm hc he

end Septic.Diagram
