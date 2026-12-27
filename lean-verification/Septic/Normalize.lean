import Septic.TraceDescent
import Septic.AffineFiber

/-! Записка 39, §3. Если расширение поля функций получено заменой
констант, то его нормализация над нормальной аффинной базой получается
той же заменой. Доказательство через след не требует выбора образующего. -/
namespace Septic
open Module
open scoped TensorProduct

variable {C E B A : Type} [Field C] [Field E] [Field B] [Field A]
    [Algebra C E] [Algebra C B] [Algebra C A] [Algebra E A] [IsScalarTower C E A]
    (R : Type) [CommRing R] [Algebra C R] [Algebra R E] [Algebra R A]
    [IsScalarTower C R E] [IsScalarTower C R A] [IsScalarTower R E A]
    (t : E ⊗[C] B ≃ₐ[E] A)

noncomputable def modelMap : R ⊗[C] B →ₐ[R] A :=
  Algebra.TensorProduct.lift (Algebra.ofId R A) (constantMap t) (fun _ _ => Commute.all _ _)

omit [Algebra R E] [IsScalarTower C R E] [IsScalarTower R E A] in
theorem modelMap_tmul (r : R) (x : B) :
    modelMap R t (r ⊗ₜ[C] x) = algebraMap R A r * constantMap t x := rfl

theorem modelMap_injective [IsFractionRing R E] :
    Function.Injective (modelMap R t) := by
  let j := IsScalarTower.toAlgHom C R E
  let g := Algebra.TensorProduct.map j (AlgHom.id C B)
  have he (z : R ⊗[C] B) : modelMap R t z = t (g z) := by
    induction z with
    | zero => simp
    | tmul r x =>
      change modelMap R t (r ⊗ₜ[C] x) = t (algebraMap R E r ⊗ₜ[C] x)
      rw [modelMap_tmul,scalar_constant,Algebra.smul_def,← IsScalarTower.algebraMap_apply]
    | add z w hz hw => rw [map_add,map_add,map_add,hz,hw]
  intro a b hab
  rw [he a,he b] at hab
  exact tensor_injection j (IsFractionRing.injective R E) B (t.injective hab)

variable [FiniteDimensional C B]

omit [Algebra R E] [IsScalarTower C R E] [IsScalarTower R E A] in
theorem modelMap_integral : (modelMap R t).range ≤ integralClosure R A := by
  rintro _ ⟨z,rfl⟩
  have hz : IsIntegral R z := Algebra.IsIntegral.isIntegral z
  exact hz.map (modelMap R t)

variable [IsFractionRing R E] [IsIntegrallyClosed R] [FiniteDimensional E A]
    [Algebra.IsSeparable C B]

omit [IsScalarTower C R E] in
theorem modelMap_range : (modelMap R t).range = integralClosure R A := by
  apply le_antisymm (modelMap_integral R t)
  intro x hx
  let b := Module.finBasis C B
  let b' := (Algebra.traceForm C B).dualBasis (traceForm_nondegenerate C B) b
  have htrace (i : Fin (finrank C B)) :
      ∃ r : R, algebraMap R E r = Algebra.trace E A (x * constantMap t (b i)) := by
    have hc : IsIntegral C (constantMap t (b i)) :=
      (Algebra.IsIntegral.isIntegral (R := C) (b i)).map (constantMap t)
    exact IsIntegrallyClosed.algebraMap_eq_of_integral
      (Algebra.isIntegral_trace ((show IsIntegral R x from hx).mul hc.tower_top))
  choose r hr using htrace
  refine ⟨∑ i, r i ⊗ₜ[C] b' i,?_⟩
  change modelMap R t _ = x
  rw [map_sum]
  refine Eq.trans ?_ (trace_expansion t b x)
  apply Finset.sum_congr rfl
  intro i _
  rw [modelMap_tmul,Algebra.smul_def,← hr i,← IsScalarTower.algebraMap_apply]

include t in
theorem normalization_equiv : Nonempty (R ⊗[C] B ≃ₐ[R] integralClosure R A) := by
  exact ⟨(AlgEquiv.ofInjective (modelMap R t) (modelMap_injective R t)).trans
    (Subalgebra.equivOfEq _ _ (modelMap_range R t))⟩

end Septic
