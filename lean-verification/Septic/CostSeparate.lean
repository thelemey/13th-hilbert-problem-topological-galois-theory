import Septic.TorusSameRange
import Septic.SplitTensor

/-! Записка 60. §3. Сравнение двух моделей по разделению всех геометрических точек. -/
namespace Septic.Cost
open Finset Module Torus
open scoped Classical TensorProduct
variable {B C P : Type} [Field B] [Field C] [Field P] [Algebra B C] [Algebra B P]
    [Algebra C P] [IsScalarTower B C P] {ι : Type} [Fintype ι]

noncomputable def evaluate (C : Type) [Field C] [Algebra B C] [Algebra C P]
    [IsScalarTower B C P] {R : Type} [CommRing R] [Algebra B R]
    (f : R →ₐ[B] (ι → P)) : C ⊗[B] R →ₐ[C] (ι → P) :=
  Algebra.TensorProduct.lift (Algebra.ofId C _) f (fun _ _ => Commute.all _ _)

omit [Fintype ι] in
theorem evaluate_tmul {R : Type} [CommRing R] [Algebra B R]
    (f : R →ₐ[B] (ι → P)) (a : C) (b : R) (i : ι) :
    evaluate C f (a ⊗ₜ[B] b) i = algebraMap C P a * f b i := rfl

omit [Fintype ι] in
theorem evaluate_mem {R : Type} [CommRing R] [Algebra B R]
    (f : R →ₐ[B] (ι → P)) (b : R) : f b ∈ (evaluate C f).range := by
  refine ⟨(1:C) ⊗ₜ[B] b,?_⟩
  funext i
  change evaluate C f (1 ⊗ₜ[B] b) i = f b i
  rw [evaluate_tmul,map_one,one_mul]

def Distinguishes {R : Type} (f : R → (ι → P)) : Prop :=
  ∀ i j, i ≠ j → ∃ a, f a i ≠ f a j

theorem separates_dimension {R : Type} [CommRing R] [Algebra B R] [FiniteDimensional B R]
    (f : R →ₐ[B] (ι → P)) (h : Distinguishes f) : Fintype.card ι ≤ finrank B R := by
  let g := evaluate P f
  have hs : Function.Surjective g := by
    apply finite_interpolation
    intro i j hij
    obtain ⟨a,ha⟩ := h i j hij
    obtain ⟨u,hu⟩ := evaluate_mem (C:=P) f a
    exact ⟨u,by rw [show g u = f a from hu];exact ha⟩
  have hr := g.toLinearMap.finrank_range_le
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective g.toLinearMap from hs),
    finrank_top,finrank_pi,finrank_baseChange] at hr
  exact hr

theorem separation_injective {R : Type} [CommRing R] [Algebra B R] [FiniteDimensional B R]
    (f : R →ₐ[B] (ι → P)) (h : Distinguishes f) (hr : finrank B R ≤ Fintype.card ι) :
    Function.Injective f := by
  letI : FiniteDimensional B f.range :=
    Module.Finite.of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  have hs : Distinguishes f.range.val := by
    intro i j hij
    obtain ⟨a,ha⟩ := h i j hij
    exact ⟨f.rangeRestrict a,ha⟩
  have he : finrank B R = finrank B f.range :=
    (hr.trans (separates_dimension f.range.val hs)).antisymm f.toLinearMap.finrank_range_le
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=f.rangeRestrict.toLinearMap) he).mpr f.rangeRestrict_surjective
  exact fun a b hab => hi (Subtype.ext hab)

theorem compare_algebras {R T : Type} [CommRing R] [CommRing T] [Algebra B R] [Algebra B T]
    [FiniteDimensional B R] [FiniteDimensional B T]
    (f : R →ₐ[B] (ι → P)) (g : T →ₐ[B] (ι → P)) (h : Distinguishes f)
    (hl : f.range ≤ g.range) (hr : finrank B R ≤ Fintype.card ι)
    (ht : finrank B T ≤ Fintype.card ι) :
    ∃ e : R ≃ₐ[B] T, ∀ b, g (e b) = f b := by
  obtain ⟨e,he⟩ := same_range f g (separation_injective f h hr) hl
    (ht.trans (separates_dimension f h))
  exact ⟨e.symm,fun b => (he (e.symm b)).symm.trans (congrArg f (e.apply_symm_apply b))⟩

end Septic.Cost
