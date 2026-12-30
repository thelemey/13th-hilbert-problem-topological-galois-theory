import Septic.CostPlace
import Septic.TorusMonomialPlace

/-! Записка 60. §4. Автоморфизм поля направлений, фиксирующий поперечный параметр, сохраняет его нормирование. -/
namespace Septic.Cost
open Polynomial IntermediateField IsLocalRing
open scoped Classical IntermediateField
variable {B M : Type} [Field B] [Field M] [Algebra B M] {t : M}
    {V : ValuationSubring M} {j : B →+* Resid V} {σ : M →+* M}

theorem radial_eval (hb : ∀ b, Reduces V (σ (algebraMap B M b)) (j b))
    (ht : Reduces V t 0) (hs : σ t = t) (P : B[X]) :
    Reduces V (σ (aeval t P)) (j (P.eval 0)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,eval_add,map_add]; exact hp.add hq
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,eval_mul,eval_C,eval_pow,eval_X,
      map_mul,map_pow,hs,map_mul,map_pow,map_zero]
    exact (hb b).mul (ht.pow n)

theorem radial_value (hb : ∀ b, Reduces V (σ (algebraMap B M b)) (j b))
    (ht : Reduces V t 0) (hs : σ t = t) (P : B[X]) (hp : P ≠ 0) :
    V.valuation (σ (aeval t P)) = V.valuation t ^ P.rootMultiplicity 0 := by
  obtain ⟨Q,hQ,hq⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  have he : j (Q.eval 0) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (fun hu => hq (dvd_iff_isRoot.mpr hu))
  have hv : V.valuation (σ (aeval t Q)) = 1 := by
    obtain ⟨u,hu,hr⟩ := radial_eval hb ht hs Q
    rw [← hu]
    exact (V.valuation_eq_one_iff u).mp ((residue_ne_zero_iff_isUnit u).mp (hr ▸ he))
  conv_lhs => rw [hQ,map_zero,sub_zero,map_mul,map_pow,aeval_X,map_mul,map_pow,hs,
    map_mul,map_pow,hv,mul_one]

theorem radial_invariant {f : B →+* Resid V}
    (hb : ∀ b, Reduces V (algebraMap B M b) (j b))
    (hf : ∀ b, Reduces V (σ (algebraMap B M b)) (f b))
    (ht : Reduces V t 0) (hs : σ t = t) {u : M} (hu : u ∈ B⟮t⟯) :
    V.valuation (σ u) = V.valuation u := by
  have he (P : B[X]) : V.valuation (σ (aeval t P)) = V.valuation (aeval t P) := by
    by_cases h : P = 0
    · simp [h]
    exact (radial_value hf ht hs P h).trans
      (radial_value (σ:=RingHom.id M) hb ht rfl P h).symm
  obtain ⟨P,Q,rfl⟩ := (mem_adjoin_simple_iff B _).mp hu
  rw [map_div₀,map_div₀,he,he,map_div₀]

end Septic.Cost
