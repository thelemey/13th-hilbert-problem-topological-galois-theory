import Septic.ThreeAction
import Septic.PencilPermutation

/-! Записка 47. Кубическое уравнение для разметки над полем E
и его поле разложения. -/
namespace Septic.Diagram
open IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E : IntermediateField k Ω}
    {x t : Label → Ω} {U W : Form Ω} {z : Row Ω}
open Polynomial

def CubicSet (E : IntermediateField k Ω) (z : Row Ω) : Prop :=
  ∃ a b c : E, ∀ u : Ω,
    u^3 + (a : Ω)*u^2 + (b : Ω)*u + (c : Ω) = 0 ↔ ∃ i, z i = u

theorem RegularPencil.over_base [IsGalois E Ω] (h : RegularPencil x t U W z)
    (hc : ConjugatePairs E x t) : CubicSet E z := by
  obtain ⟨hl,hr,_⟩ := h.descend hc
  let A : Form E := fun i j => ⟨U i j,hl i j⟩
  let B : Form E := fun i j => ⟨W i j,hr i j⟩
  refine ⟨slope B A / determinant B,slope A B / determinant B,
    determinant A / determinant B,fun u => ?_⟩
  have ha : mapForm E.val.toRingHom A = U := rfl
  have hb : mapForm E.val.toRingHom B = W := rfl
  rw [← h.branches,← cubic_eval]
  change u^3 + E.val.toRingHom (slope B A / determinant B)*u^2 +
    E.val.toRingHom (slope A B / determinant B)*u + E.val.toRingHom (determinant A / determinant B) = 0 ↔ _
  rw [map_div₀,map_div₀,map_div₀,← slope_map,← slope_map,← determinant_map,← determinant_map,
    ha,hb]
  have hn := h.lead
  simp only [cubic,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  field_simp
  ring_nf

theorem monic_eval {F M : Type} [Field F] [Field M] [Algebra F M] (a b c : F) (u : M) :
    aeval u (X^3 + C a * X^2 + C b * X + C c) =
    u^3 + algebraMap F M a*u^2 + algebraMap F M b*u + algebraMap F M c := by
  simp only [map_add,map_mul,map_pow,aeval_X,aeval_C]

theorem CubicSet.splitting [IsAlgClosed Ω] [CharZero Ω] (h : CubicSet E z) :
    FiniteDimensional E (adjoin E (Set.range z)) ∧ IsGalois E (adjoin E (Set.range z)) := by
  obtain ⟨a,b,c,he⟩ := h
  let P := X^3 + C a * X^2 + C b * X + C c
  have hd : P.natDegree = 3 := by unfold P; compute_degree!
  have hn : P ≠ 0 := by intro hh; simp [hh] at hd
  have hr : P.rootSet Ω = Set.range z := by
    ext u
    rw [mem_rootSet_of_ne hn,Set.mem_range,← he]
    exact iff_of_eq (congrArg (· = 0) (monic_eval a b c u))
  let B := adjoin E (Set.range z)
  haveI : IsSplittingField E B P := by
    unfold B
    rw [← hr]
    exact adjoin_rootSet_isSplittingField (IsAlgClosed.splits_codomain _)
  letI := IsSplittingField.finiteDimensional B P
  letI : Normal E B := Normal.of_isSplittingField P
  exact ⟨inferInstance,⟨⟩⟩

theorem RegularPencil.label_order [IsGalois E Ω] [IsAlgClosed Ω] [CharZero Ω]
    (h : RegularPencil x t U W z) (hc : ConjugatePairs E x t) :
    let B := adjoin E (Set.range z)
    FiniteDimensional E B ∧ IsGalois E B ∧ Module.finrank E B ≤ 6 ∧ IsSolvable (B ≃ₐ[E] B) := by
  intro B
  obtain ⟨hd,hg⟩ := (h.over_base hc).splitting
  have ho := three_action (E := E) h.distinct fun σ =>
    h.permutation σ.toRingEquiv (h.fixed_pairs hc σ).1 (h.fixed_pairs hc σ).2
  exact ⟨hd,hg,(IsGalois.card_aut_eq_finrank E B).symm.le.trans ho.1,ho.2⟩

end Septic.Diagram
