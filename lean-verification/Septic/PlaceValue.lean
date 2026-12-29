import Septic.VerticalDivisor

/-! Записка 49, §7. Значения функций с вычетами в поле констант и специализация уравнения. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm Cubic
variable {o w : Place F M} {a b : F}

noncomputable def constResidue (w : Place F M) : F →+* Resid w.val.valuationSubring :=
  (IsLocalRing.residue _).comp ((algebraMap F M).codRestrict
    w.val.valuationSubring.toSubring w.property.2)

def Value (w : Place F M) (x : M) (a : F) : Prop :=
  Reduces w.val.valuationSubring x (constResidue w a)

theorem value_const (w : Place F M) (a : F) : Value w (algebraMap F M a) a :=
  ⟨⟨_,w.property.2 a⟩,rfl,rfl⟩

theorem value_iff : Value w x a ↔ w.val (x-algebraMap F M a) < 1 := by
  have ha : Reduces w.val.valuationSubring _ (constResidue w a) := value_const w a
  refine ⟨fun h => ((show Reduces _ _ _ from h).sub ha).val_lt.mpr (sub_self _),fun h => ?_⟩
  have hx : w.val x ≤ 1 := by
    simpa only [sub_add_cancel] using w.val.map_add_le h.le (w.property.2 a)
  let t : w.val.valuationSubring := ⟨x,hx⟩
  have ht : Reduces w.val.valuationSubring x (IsLocalRing.residue _ t) := ⟨t,rfl,rfl⟩
  rw [Value,← sub_eq_zero.mp ((ht.sub ha).val_lt.mp h)]
  exact ht

theorem value_exists [IsAlgClosed F] (h : CurveField F M) (hx : w.val x ≤ 1) :
    ∃ a : F, Value w x a := by
  obtain ⟨a,ha⟩ := h.residue w.property hx
  exact ⟨a,value_iff.mpr ha⟩

theorem value_model {p : F} (he : y^2 = x^3+3*algebraMap F M (p/(1728-p))*x+
    2*algebraMap F M (p/(1728-p))) (ha : Value w x a) (hb : Value w y b) :
    OnModel p a b := by
  let V := w.val.valuationSubring
  have hu := value_const w (p/(1728-p))
  unfold Value at ha hb hu
  have hr := (ha.pow 3).add (((Reduces.ofNat V 3).mul hu).mul ha)
  have ht := hr.add ((Reduces.ofNat V 2).mul hu)
  rw [← he] at ht
  unfold OnModel
  apply (constResidue w).injective
  simp only [map_add,map_pow,map_mul,map_ofNat]
  exact (hb.pow 2).unique ht

end Septic.Pic
