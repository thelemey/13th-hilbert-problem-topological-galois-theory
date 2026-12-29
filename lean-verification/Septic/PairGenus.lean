import Septic.PairEstimates
import Septic.ConstantGenus

/-! Записка 49, §7. Обе оценки через род исходного поля D. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation Density InvariantForm
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]
    [IsAlgClosed M] {D : IntermediateField k M}
    {x t : Label → M} {U W : Form M} {z : Row M} {a b c : M}

def BaseEstimates (D : IntermediateField k M) {x t : Label → M} {U W : Form M}
    {z : Row M} (h : RegularPencil x t U W z) {a b c : M} (hx : RootLabels a b c x) : Prop :=
  ∀ i l : Fin 3, i ≠ l →
    let F := pairBase k (familyJ U W z i) (familyJ U W z l)
    ∃ (p q : F) (P : Label → Points (model p) M) (Q : Label → Points (model q) M),
      IsBlock h hx i p P ∧ IsBlock h hx l q Q ∧ Generates (fourteen P Q) ∧
        let A := adjoin F (D : Set M)
        let R := pointField (fourteen P Q) ⊔ A
        R.FG ∧ CurveField F A ∧ gapGenus F A = gapGenus k D ∧
          ∀ K : IntermediateField F M, K.FG → R ≤ K → CurveField F K ∧ A < K ∧
            14 + gapGenus k D ≤ gapGenus F K ∧ 2 * gapGenus k D ≤ gapGenus F K + 1

variable [IsAlgClosed k]

omit [IsAlgClosed M] [CharZero M] in
theorem genus_adjoin (F : IntermediateField k M) [IsAlgClosed F]
    (hd : CurveField k D)
    (ht : ∀ a ∈ D, Transcendental k a → Transcendental F a)
    (ha : CurveField F (adjoin F (D : Set M))) :
    gapGenus F (adjoin F (D : Set M)) = gapGenus k D := by
  let A := adjoin F (D : Set M)
  let j : D →ₐ[k] A := D.val.codRestrict (A.restrictScalars k).toSubalgebra
    (fun x => subset_adjoin F _ x.property)
  have he : adjoin F (Set.range j) = ⊤ := by
    apply IntermediateField.map_injective A.val
    rw [adjoin_map,← Set.range_comp]
    have hh : Set.range (A.val ∘ j) = (D : Set M) := by
      ext t
      exact ⟨by rintro ⟨u,rfl⟩; exact u.property,fun h => ⟨⟨t,h⟩,rfl⟩⟩
    rw [hh]
    ext t
    exact ⟨fun h => ⟨⟨t,h⟩,trivial,rfl⟩,by rintro ⟨u,_,rfl⟩; exact u.property⟩
  apply hd.constants_genus ha he
  intro u hu hb
  exact ht _ u.property (fun h => hu ((isAlgebraic_algHom_iff D.val D.val.injective).mp h))
    (hb.algHom A.val)

theorem Prepared.base_estimates (h : Prepared D x t U W z)
    (hx : RootLabels a b c x) (hd : CurveField k D) (hs : PairEstimates D h.regular hx) :
    BaseEstimates D h.regular hx := by
  intro i l hil F
  obtain ⟨p,q,P,Q,hP,hQ,hg,hR,hA,hK⟩ := hs i l hil
  letI : IsAlgClosed F := (algebraicClosure.isAlgClosure
    k⟮familyJ U W z i,familyJ U W z l⟯ M).isAlgClosed
  have he := genus_adjoin F hd (fun _ hu hn => moving_in_subfield (h.relative.j i l hil) hu hn) hA
  refine ⟨p,q,P,Q,hP,hQ,hg,hR,hA,he,?_⟩
  intro K hfg hl
  rw [← he]
  exact hK K hfg hl

end Septic.Diagram
