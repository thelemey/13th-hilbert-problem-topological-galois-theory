import Septic.RegularTensor
import Septic.IntegralProduct

/-! Записка 52. Поле функций произведения и трансцендентность над расширенными константами. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical TensorProduct IntermediateField
variable {k M K N : Type} [Field k] [Field M] [Field K] [Field N]
    [Algebra k M] [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N]
    {j : M →ₐ[k] N} {s : M}

theorem parameter_independent [IsAlgClosed K] (hi : Function.Injective (tensorEval K j))
    (hs : Transcendental k s) : Transcendental K (j s) := by
  intro ha
  have hh : j s ∈ algebraicClosure K N := mem_algebraicClosure_iff.mpr ha
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K N)] at hh
  obtain ⟨a,ha⟩ := mem_bot.mp hh
  have h : a ⊗ₜ[k] (1 : M) = (1:K) ⊗ₜ[k] s := by
    apply hi
    rw [tensorEval_tmul,tensorEval_tmul,map_one,map_one,mul_one,one_mul,ha]
  obtain ⟨p,hp⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k K).injective)
  have ho : p 1 = 1 := by simpa using DFunLike.congr_fun hp (1 : k)
  have he := congrArg (TensorProduct.lid k M) (congrArg (p.rTensor M) h)
  rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,TensorProduct.lid_tmul,
    TensorProduct.lid_tmul,ho,one_smul,Algebra.smul_def,mul_one] at he
  exact hs (he ▸ isAlgebraic_algebraMap (p a))

theorem product_generates (j : M →ₐ[k] N)
    (hf : ∀ a : N, ∃ u v, tensorEval K j v ≠ 0 ∧ a * tensorEval K j v = tensorEval K j u) :
    adjoin K (Set.range j) = ⊤ := by
  let T := adjoin K (Set.range j)
  have hi (u) : tensorEval K j u ∈ T := by
    induction u with
    | zero => rw [map_zero]; exact T.zero_mem
    | add _ _ h h' => rw [map_add]; exact T.add_mem h h'
    | tmul x y =>
      rw [tensorEval_tmul]
      exact T.mul_mem (T.algebraMap_mem _) (subset_adjoin K _ (Set.mem_range_self y))
  apply top_le_iff.mp
  intro a _
  obtain ⟨u,v,hv,he⟩ := hf a
  exact (eq_div_iff hv).mpr he ▸ T.div_mem (hi u) (hi v)

theorem product_exists (k M K : Type) [Field k] [IsAlgClosed k] [Field M] [Field K]
    [Algebra k M] [Algebra k K] :
    ∃ (N : Type) (_ : Field N) (_ : Algebra K N) (_ : Algebra k N)
      (_ : IsScalarTower k K N) (j : M →ₐ[k] N),
      Function.Injective (tensorEval K j) ∧ adjoin K (Set.range j) = ⊤ := by
  let R := K ⊗[k] M
  letI : IsDomain R := integral_product k K M
  let N := FractionRing R
  let f := algebraMap R N
  letI : IsScalarTower k K N := IsScalarTower.of_algebraMap_eq (R:=k) (S:=K) (A:=N) fun a =>
    congrArg f (IsScalarTower.algebraMap_apply k K R a)
  letI : IsScalarTower k R N := IsScalarTower.of_algebraMap_eq (R:=k) (S:=R) (A:=N) fun _ => rfl
  let i : M →ₐ[k] R := Algebra.TensorProduct.includeRight
  let j := (IsScalarTower.toAlgHom k R N).comp i
  have he (z : K ⊗[k] M) : tensorEval K j z = f z := by
    induction z with
    | zero => simp
    | add _ _ h h' => rw [map_add,h,h',map_add]
    | tmul x y =>
      change f (x ⊗ₜ[k] (1:M)) * f ((1:K) ⊗ₜ[k] y) = f _
      rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  have hi : Function.Injective f := IsFractionRing.injective R N
  refine ⟨N,_,_,_,_,j,fun x y h => hi ((he x).symm.trans (h.trans (he y))),product_generates j ?_⟩
  intro x
  obtain ⟨a,b,hn,h⟩ := IsFractionRing.div_surjective (A:=R) x
  have hb : f (b:R) ≠ 0 := (map_ne_zero_iff f hi).mpr (nonZeroDivisors.ne_zero hn)
  exact ⟨a,b,by rw [he]; exact hb,by rw [he,he]; exact (eq_div_iff hb).mp h.symm⟩

end Septic.Ninety
