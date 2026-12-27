import Septic.StepDescent
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Записка 39, §3. Смена поля констант при отсутствии новых
алгебраических элементов. Сначала конечное сепарабельное расширение. -/
namespace Septic
open IntermediateField Module
open scoped IntermediateField TensorProduct

variable {C E K Ω : Type} [Field C] [Field E] [Field K] [Field Ω]
    [Algebra C E] [Algebra C K] [Algebra C Ω] [Algebra E Ω] [IsScalarTower C E Ω]

theorem regular_degree (hc : algebraicClosure C E = ⊥) {x : Ω} (hx : IsAlgebraic C x) :
    (minpoly E x).natDegree = (minpoly C x).natDegree := by
  apply le_antisymm
  · have hh := Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower C E x)
      (Polynomial.map_ne_zero (minpoly.ne_zero hx.isIntegral))
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap C E).injective] at hh
  · by_contra! h
    obtain ⟨n,hn⟩ := new_coeff hx h
    apply hn
    rw [← hc]
    exact mem_algebraicClosure_iff.mpr (algebraic_coeff C hx n)

variable (E)
noncomputable def tensorEval (f : K →ₐ[C] Ω) : E ⊗[C] K →ₐ[E] Ω :=
  Algebra.TensorProduct.lift (Algebra.ofId E Ω) f (fun _ _ => Commute.all _ _)

theorem tensorEval_tmul (f : K →ₐ[C] Ω) (a : E) (x : K) :
    tensorEval E f (a ⊗ₜ[C] x) = algebraMap E Ω a * f x := rfl

variable {E}

theorem finite_tensor_injective (hc : algebraicClosure C E = ⊥)
    [FiniteDimensional C K] [Algebra.IsSeparable C K] (f : K →ₐ[C] Ω) :
    Function.Injective (tensorEval E f) := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element C K
  have ha := Algebra.IsAlgebraic.isAlgebraic (R := C) x
  have hb : IsAlgebraic C (f x) := (ha.isIntegral.map f).isAlgebraic
  have he : finrank E E⟮f x⟯ = finrank C K := by
    rw [adjoin.finrank (hb.tower_top E).isIntegral, regular_degree hc hb,
      minpoly.algHom_eq f f.injective, ← adjoin.finrank ha.isIntegral, hx,
      IntermediateField.finrank_top']
  let T := tensorEval E f
  have hl : E⟮f x⟯.toSubalgebra ≤ T.range := by
    rw [adjoin_simple_toSubalgebra_of_integral (hb.tower_top E).isIntegral,
      Algebra.adjoin_le_iff,Set.singleton_subset_iff]
    exact ⟨1 ⊗ₜ[C] x,by
      change tensorEval E f (1 ⊗ₜ[C] x) = _
      rw [tensorEval_tmul,map_one,one_mul]⟩
  have hsub : E⟮f x⟯.toSubalgebra.toSubmodule ≤ LinearMap.range T.toLinearMap := hl
  have hge : finrank E E⟮f x⟯ ≤ finrank E (LinearMap.range T.toLinearMap) :=
    Submodule.finrank_mono hsub
  have hr := T.toLinearMap.finrank_range_add_finrank_ker
  rw [finrank_baseChange] at hr
  rw [he] at hge
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp
    (show finrank E (LinearMap.ker T.toLinearMap) = 0 by omega))

noncomputable def tensorInclusion (E : Type) [Field E] [Algebra C E]
    (B : IntermediateField C K) : E ⊗[C] B →ₐ[E] E ⊗[C] K :=
  Algebra.TensorProduct.map (AlgHom.id E E) B.val

theorem tensorInclusion_mono {B D : IntermediateField C K} (h : B ≤ D)
    {t : E ⊗[C] K} (ht : t ∈ (tensorInclusion E B).range) :
    t ∈ (tensorInclusion E D).range := by
  obtain ⟨s,rfl⟩ := ht
  refine ⟨Algebra.TensorProduct.map (AlgHom.id E E) (inclusion h) s,?_⟩
  change tensorInclusion E D _ = tensorInclusion E B s
  induction s with
  | zero => simp
  | tmul a b => rfl
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem finite_tensor_support [Algebra.IsAlgebraic C K] (t : E ⊗[C] K) :
    ∃ B : IntermediateField C K, FiniteDimensional C B ∧ t ∈ (tensorInclusion E B).range := by
  induction t with
  | zero => exact ⟨⊥,inferInstance,Subalgebra.zero_mem _⟩
  | tmul a b =>
    exact ⟨C⟮b⟯,adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic b).isIntegral,
      a ⊗ₜ[C] (⟨b,mem_adjoin_simple_self C b⟩ : C⟮b⟯),rfl⟩
  | add x y hx hy =>
    obtain ⟨B,hB,hx⟩ := hx
    obtain ⟨D,hD,hy⟩ := hy
    exact ⟨B ⊔ D,inferInstance,Subalgebra.add_mem _
      (tensorInclusion_mono le_sup_left hx) (tensorInclusion_mono le_sup_right hy)⟩

theorem regular_tensor_injective (hc : algebraicClosure C E = ⊥)
    [CharZero C] [Algebra.IsAlgebraic C K] (f : K →ₐ[C] Ω) :
    Function.Injective (tensorEval E f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  obtain ⟨B,hB,s,rfl⟩ := finite_tensor_support t
  have he : tensorEval E (f.comp B.val) s = tensorEval E f (tensorInclusion E B s) := by
    clear ht
    induction s with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  have hs : s = 0 := finite_tensor_injective hc (f.comp B.val)
    (he.trans (ht.trans (map_zero _).symm))
  rw [hs]
  exact map_zero _

theorem regular_tensor_domain (hc : algebraicClosure C E = ⊥)
    (K : Type) [Field K] [Algebra C K] [CharZero C] [Algebra.IsAlgebraic C K] :
    IsDomain (E ⊗[C] K) := by
  let f : K →ₐ[C] AlgebraicClosure E := IsAlgClosed.lift
  exact Function.Injective.isDomain (tensorEval E f) (regular_tensor_injective hc f)

theorem regular_tensor_field (hc : algebraicClosure C E = ⊥)
    (K : Type) [Field K] [Algebra C K] [CharZero C] [Algebra.IsAlgebraic C K] :
    IsField (E ⊗[C] K) := by
  letI := regular_tensor_domain hc K
  exact Algebra.TensorProduct.isField_of_isAlgebraic C E K (.inr inferInstance)

theorem regular_tensor_equiv (hc : algebraicClosure C E = ⊥) [CharZero C]
    [FiniteDimensional C K] [FiniteDimensional E Ω] (f : K →ₐ[C] Ω)
    (hdeg : finrank C K = finrank E Ω) : Nonempty (E ⊗[C] K ≃ₐ[E] Ω) := by
  have hi := regular_tensor_injective hc f
  have he : finrank E (E ⊗[C] K) = finrank E Ω := finrank_baseChange.trans hdeg
  exact ⟨AlgEquiv.ofBijective (tensorEval E f) ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (tensorEval E f).toLinearMap) he).mp hi⟩⟩

end Septic
