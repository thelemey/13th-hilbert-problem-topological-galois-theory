import Septic.TowerStep
import Mathlib.Tactic.NormNum

/-! Записки 02, 39. Переход между полем аргументов степени
трансцендентности не выше двух и двумя явными аргументами. -/
namespace Septic
open IntermediateField Cardinal
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E B : IntermediateField k Ω}

theorem trdeg_generators (k : Type) [Field k] [Algebra k Ω] {ι : Type} (y : ι → Ω) :
    Algebra.trdeg k (adjoin k (Set.range y)) ≤ #ι := by
  let R := Algebra.adjoin k (Set.range y)
  let s : Set R := R.val ⁻¹' Set.range y
  have hs : Algebra.adjoin k s = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  letI : Algebra.IsAlgebraic (Algebra.adjoin k s) R := by
    rw [hs]
    exact ⟨fun x => isAlgebraic_algebraMap (A := R) (⟨x, trivial⟩ : (⊤ : Subalgebra k R))⟩
  have hdeg := trdeg_add_eq k R (A := adjoin k (Set.range y))
  rw [trdeg_eq_zero (R := R), add_zero] at hdeg
  rw [← hdeg]
  let f : s → Set.range y := fun x => ⟨R.val x,x.property⟩
  have hf : Function.Injective f :=
    fun a b he => Subtype.ext (Subtype.ext (congrArg (fun z : Set.range y => (z : Ω)) he))
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk k s).trans
    ((Cardinal.mk_le_of_injective hf).trans Cardinal.mk_range_le)

theorem two_parameters (F : IntermediateField k Ω) (ht : Algebra.trdeg k F < 3) :
    ∃ y : Fin 2 → F, Algebra.IsAlgebraic (adjoin k (Set.range y)) F := by
  obtain ⟨s,hb⟩ := exists_isTranscendenceBasis k F
  have hh : #s ≤ #(Fin 2) := by
    rw [hb.cardinalMk_eq_trdeg,Cardinal.mk_fin,← Order.lt_succ_iff, Cardinal.succ_natCast]
    norm_num
    exact ht
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hh
  let y : Fin 2 → F := Function.extend e Subtype.val (fun _ => 0)
  have he : Set.range (Subtype.val : s → F) ⊆ Set.range y := by
    rintro _ ⟨a,rfl⟩
    exact ⟨e a,e.injective.extend_apply _ _ a⟩
  have hs := hb.isAlgebraic
  refine ⟨y,⟨fun x => ?_⟩⟩
  exact IsAlgebraic.tower_top_of_subalgebra_le
    ((Algebra.adjoin_mono he).trans (algebra_adjoin_le_adjoin k _))
    (Algebra.IsAlgebraic.isAlgebraic x)

omit [Algebra k Ω] in
theorem algebraic_lift_into {L : Type} [Field L] [Algebra k L] [Algebra L Ω]
    (F : IntermediateField k L) (T : IntermediateField k F) {x : Ω}
    (h : IsAlgebraic T x) : IsAlgebraic (lift T) x := by
  letI : Algebra T (lift T) := (liftAlgEquiv T).toAlgHom.toAlgebra
  letI : IsScalarTower T (lift T) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h.tower_top (lift T)

theorem step_iff_two_parameters :
    Step E B ↔ ∃ (y : Fin 2 → E) (x : Ω),
      IsAlgebraic (adjoin k (Set.range y)) x ∧ B = (E⟮x⟯).restrictScalars k := by
  rw [step_iff_adjoin]
  constructor
  · rintro ⟨F,ht,x,hx,hb⟩
    obtain ⟨y,hy⟩ := two_parameters F ht
    let T := adjoin k (Set.range y)
    have ha : IsAlgebraic T x := hx.isIntegral.trans_isAlgebraic T
    refine ⟨Subtype.val ∘ y,x,?_,hb⟩
    rw [Set.range_comp, ← lift_adjoin]
    exact algebraic_lift_into F T ha
  · rintro ⟨y,x,hx,hb⟩
    have hh := trdeg_generators k y
    rw [Cardinal.mk_fin] at hh
    exact ⟨_,hh.trans_lt (by norm_num),x,hx,hb⟩

theorem Step.trdeg (h : Step E B) : Algebra.trdeg k B = Algebra.trdeg k E := by
  letI := h.finite
  have he := trdeg_add_eq k E (A := extendScalars h.le)
  rw [trdeg_eq_zero (R := E), add_zero] at he
  exact he.symm

theorem Tower.trdeg (h : Tower K E) : Algebra.trdeg k E = Algebra.trdeg k K := by
  induction h with
  | refl => rfl
  | snoc _ step ih => exact step.trdeg.trans ih

end Septic
