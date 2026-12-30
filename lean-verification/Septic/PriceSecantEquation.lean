import Septic.PriceCurveTensor
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Записка 58. §8. Совпадение одной координаты общей гиперплоскости вынуждает совпадение всех. -/
namespace Septic.Price
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k U Ω I : Type} [Field k] [Field U] [Field Ω] [Algebra k U]
    [Algebra k Ω] [Algebra U Ω] [IsScalarTower k U Ω]
    [Fintype I] {t : I → Ω} {f : I → U} {q : I} {φ : U →ₐ[k] Ω}

theorem algebraic_coordinates {k U B Ω : Type} [Field k] [Field U] [Field B] [Field Ω]
    [Algebra k U] [Algebra k B] [Algebra k Ω] [Algebra B Ω] [IsScalarTower k B Ω]
    {φ : U →ₐ[k] Ω} {a : U} (hu : Algebra.IsAlgebraic k⟮a⟯ U)
    (ha : IsAlgebraic B (φ a)) (x : U) : IsAlgebraic B (φ x) := by
  letI : Algebra.IsAlgebraic B (Algebra.adjoin B {φ a}) :=
    (Subalgebra.isAlgebraic_iff _).mp (Algebra.isAlgebraic_adjoin_singleton_iff.mpr ha)
  exact (algebraic_image (B:=B) φ hu x).restrictScalars _

def Secant (t : I → Ω) (f : I → U) (φ : U →ₐ[k] Ω) : Prop :=
  ∑ i, t i * (φ (f i) - algebraMap U Ω (f i)) = 0

theorem Secant.separates (h : Secant t f φ)
    (ht : AlgebraicIndependent U t) (hu : Algebra.IsAlgebraic k⟮f q⟯ U)
    (hd : ∃ i, φ (f i) ≠ algebraMap U Ω (f i)) :
    φ (f q) ≠ algebraMap U Ω (f q) := by
  intro he
  have ha : IsAlgebraic U (φ (f q)) := by rw [he];exact isAlgebraic_algebraMap _
  let C := algebraicClosure U Ω
  let c (i : I) : C := ⟨_,C.sub_mem (mem_algebraicClosure_iff.mpr
    (algebraic_coordinates hu ha (f i))) (C.algebraMap_mem (f i))⟩
  have hs : ∑ i, c i • t i = 0 := by
    refine Eq.trans ?_ (show ∑ i, t i * (φ (f i) - algebraMap U Ω (f i)) = 0 from h)
    exact sum_congr rfl fun i _ => mul_comm _ (t i)
  obtain ⟨i,hi⟩ := hd
  have hz := Fintype.linearIndependent_iff.mp ht.algebraicClosure.linearIndependent c hs i
  exact hi (sub_eq_zero.mp (congrArg Subtype.val hz))

omit [IsScalarTower k U Ω] in
theorem Secant.solve (h : Secant t f φ) (hn : φ (f q) ≠ algebraMap U Ω (f q)) :
    t q = (0 - ∑ i ∈ univ.erase q, t i * (φ (f i) - algebraMap U Ω (f i))) /
      (φ (f q) - algebraMap U Ω (f q)) := by
  rw [eq_div_iff (sub_ne_zero.mpr hn),eq_sub_iff_add_eq]
  rw [add_sum_erase _ (fun i => t i * (φ (f i) - algebraMap U Ω (f i))) (mem_univ q)]
  exact h

end Septic.Price
