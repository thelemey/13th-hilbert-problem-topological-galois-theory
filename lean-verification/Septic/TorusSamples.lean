import Septic.TorusDirectCost
import Mathlib.Algebra.Polynomial.RingDivision

/-! Записка 57. §3. Алгебра уравнения внутри функций на множестве корней, в том числе после приводимой смены базы. -/
namespace Septic.Torus
open Finset Module
open scoped Classical TensorProduct
variable {C Ω : Type} [Field C] [Field Ω] [Algebra C Ω] {ι : Type} [Fintype ι] {n : ℕ}

open Polynomial

variable {p : Polynomial C} {z : ι → Ω}

theorem sample_root (hp : p.map (algebraMap C Ω) = pointsPolynomial univ z)
    (i : ι) : aeval (z i) p = 0 := by
  rw [← eval_map_algebraMap,hp,pointsPolynomial,eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp)

noncomputable def sample (hp : p.map (algebraMap C Ω) = pointsPolynomial univ z) :
    AdjoinRoot p →ₐ[C] (ι → Ω) where
  toFun a i := AdjoinRoot.liftHom p (z i) (sample_root hp i) a
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  commutes' a := funext fun _ => AlgHom.commutes _ a

theorem sample_mk (hp : p.map (algebraMap C Ω) = pointsPolynomial univ z)
    (q : Polynomial C) (i : ι) :
    sample hp (AdjoinRoot.mk p q) i = aeval (z i) q :=
  AdjoinRoot.liftHom_mk p (sample_root hp i)

theorem sample_generator (hp : p.map (algebraMap C Ω) = pointsPolynomial univ z) :
    sample hp (AdjoinRoot.root p) = z :=
  funext fun i => AdjoinRoot.liftHom_root p (sample_root hp i)

theorem sample_injective (hp : p.map (algebraMap C Ω) = pointsPolynomial univ z)
    (hi : Function.Injective z) : Function.Injective (sample hp) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  induction x using AdjoinRoot.induction_on with
  | ih q =>
    rw [AdjoinRoot.mk_eq_zero,← Polynomial.map_dvd_map' (algebraMap C Ω),hp,pointsPolynomial]
    apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hi)
    intro i
    rw [dvd_iff_isRoot,IsRoot,eval_map_algebraMap,← sample_mk hp]
    exact congrFun hx i

theorem sample_range (hp : p.map (algebraMap C Ω) = pointsPolynomial univ z)
    {R : Type} [CommRing R] [Algebra C R] (f : R →ₐ[C] (ι → Ω))
    (h : z ∈ f.range) : (sample hp).range ≤ f.range := by
  rintro _ ⟨a,rfl⟩
  change sample hp a ∈ f.range
  induction a using AdjoinRoot.induction_on with
  | ih q =>
    rw [← AdjoinRoot.aeval_eq]
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [map_add,map_add];exact add_mem hq hr
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,map_mul,map_pow,
        AlgHom.commutes,sample_generator]
      exact mul_mem (f.range.algebraMap_mem _) (pow_mem h _)

theorem sample_size (hp : p.map (algebraMap C Ω) = pointsPolynomial univ z) :
    FiniteDimensional C (AdjoinRoot p) ∧ finrank C (AdjoinRoot p) = Fintype.card ι := by
  have hm : p.Monic := (algebraMap C Ω).injective.monic_map_iff.mpr
    (hp.symm ▸ monic_prod_X_sub_C z univ)
  refine ⟨Module.Finite.of_basis (AdjoinRoot.powerBasis' hm).basis,?_⟩
  have hf : finrank C (AdjoinRoot p) = p.natDegree := finrank_quotient_span_eq_natDegree
  rw [hf,← hm.natDegree_map (algebraMap C Ω),hp,pointsPolynomial,
    natDegree_finset_prod_X_sub_C_eq_card,card_univ]

end Septic.Torus
