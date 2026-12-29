import Septic.DefinedBlocks
import Septic.PairGenus

/-! Записка 49, §§4–7. Применение обеих оценок к полю геометрического слоя. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Deformation Density InvariantForm
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {A E : IntermediateField k M}
    {x t : Label → M} {U W : Form M} {z : Row M} {a b c : M} [CharZero M]

def FiberEstimates (D A : IntermediateField k M) {x t : Label → M} {U W : Form M}
    {z : Row M} (h : RegularPencil x t U W z) {a b c : M} (hx : RootLabels a b c x) : Prop :=
  ∀ i l : Fin 3, i ≠ l →
    let F := pairBase k (familyJ U W z i) (familyJ U W z l)
    let B := adjoin F (D : Set M)
    let C := adjoin F (A : Set M)
    CurveField F B ∧ CurveField F C ∧ B < C ∧ gapGenus F B = gapGenus k D ∧
      14 + gapGenus k D ≤ gapGenus F C ∧ 2 * gapGenus k D ≤ gapGenus F C + 1 ∧
        ∃ (p q : F) (P : Label → Points (model p) M) (Q : Label → Points (model q) M),
          IsBlock h hx i p P ∧ IsBlock h hx l q Q ∧ Generates (fourteen P Q) ∧
            pointField (fourteen P Q) ≤ C

theorem BaseEstimates.fiber {D : IntermediateField k M} {h : RegularPencil x t U W z}
    {hx : RootLabels a b c x} (hs : BaseEstimates D h hx) (hd : D ≤ A)
    (hf : A.FG) (he : DefinedBlocks A h hx) : FiberEstimates D A h hx := by
  intro i l hil F B C
  obtain ⟨p,q,P,Q,hP,hQ,hg,_,hB,hgB,hK⟩ := hs i l hil
  have hh (m) : DefinedPoint A (fourteen P Q m) := by
    rcases m with m|m
    · exact he i F p P hP m
    exact he l F q Q hQ m
  have hp : pointField (fourteen P Q) ≤ C := by
    apply adjoin_le_iff.mpr
    rintro _ (⟨m,rfl⟩|⟨m,rfl⟩)
    · exact subset_adjoin F _ (hh m).1
    exact subset_adjoin F _ (hh m).2
  have hb : B ≤ C := adjoin_le_iff.mpr fun _ hu => subset_adjoin F _ (hd hu)
  obtain ⟨hC,hlt,h₁,h₂⟩ := hK C (ConstantCurve.join_fg F hf) (sup_le hp hb)
  exact ⟨hB,hC,hlt,hgB,h₁,h₂,p,q,P,Q,hP,hQ,hg,hp⟩

theorem fg_extension (B : IntermediateField E M) [FiniteDimensional E B]
    (he : E.FG) : (B.restrictScalars k).FG := by
  obtain ⟨y,hy⟩ := Field.exists_primitive_element E B
  have hh := congrArg (fun S : IntermediateField E B => lift S) hy
  dsimp only at hh
  rw [lift_adjoin,lift_top,Set.image_singleton] at hh
  rw [← hh,restrictScalars_adjoin_eq_sup]
  exact fg_sup he (fg_adjoin_of_finite (Set.finite_singleton _))

end Septic.Diagram
