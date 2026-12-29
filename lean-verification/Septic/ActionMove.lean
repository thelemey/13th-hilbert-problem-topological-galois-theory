import Septic.ClassAction
import Septic.PushFunctor

/-! Записка 49, §7. Переход к конечному накрытию сохраняет описание на общих местах. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {p : F} {x y : M} {v : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine Diagram Deformation Twist InvariantForm Cubic
variable {o w : Place F M} {a b : F}
open Filter
variable {W : WeierstrassCurve F} {r z m : M} {c d s : F}
variable {P Q : Points W M} {f g : Pic0 F M →+ W.toAffine.Point}
    {K : Type} [Field K] [Algebra F K] [CharZero K] [IsAlgClosed F] {j : M →ₐ[F] K}

theorem Transfer.tendsto (hK : CurveField F K) (c : Transfer j) :
    Tendsto c.lower cofinite cofinite := by
  apply le_cofinite_iff_eventually_ne.mpr
  intro u
  rw [eventually_map]
  obtain ⟨t,ht,ho⟩ := uniformizer_order u.property.1
  filter_upwards [eventual_unit hK ((map_ne_zero_iff j j.injective).mpr ht)] with w hw
  intro he
  have hh : (c.lower w).val t < 1 := by rw [he]; exact (order_pos _ ht).mp (by omega)
  exact (show w.val (j t) < 1 from (c.lies w).small t hh).ne hw

omit [CharZero K] [IsAlgClosed F] in
theorem At.lift (c : Transfer j) {v : Place F K} {A : W.toAffine.Point}
    (h : At (c.lower v) P A) : At v (Point.map j P) A := by
  cases P <;> cases A <;> simp only [At] at h <;> try contradiction
  · trivial
  exact ⟨(c.value v _).mp h.1,(c.value v _).mp h.2⟩

theorem Represents.comp (hK : CurveField F K) (c : Transfer j) (hf : Represents P f) :
    Represents (Point.map j P) (f.comp c.push) := by
  obtain ⟨R,hr,he⟩ := hf
  refine ⟨R ∘ c.lower,?_,?_⟩
  · filter_upwards [(c.tendsto hK).eventually hr] with w hw
    exact At.lift c hw
  intro a b
  rw [AddMonoidHom.comp_apply,c.pair,he]
  rfl

end Septic.Pic
