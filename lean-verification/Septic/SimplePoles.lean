import Septic.CrossRank

/-! Записка 43, §4. Сумма простых дробей с различными полюсами
и хотя бы одним ненулевым числителем не обращается в нуль на
трансцендентном аргументе. -/
namespace Septic
open Polynomial Finset Module
variable {F M : Type} [Field F] [Field M] [Algebra F M]

theorem pole_numerator {t c : Label → F} (hi : Function.Injective t) (hc : c ≠ 0) :
    (∑ i, C (c i) * ∏ j ∈ univ.erase i, (C (t j) - X)) ≠ (0 : F[X]) := by
  intro he
  apply hc
  funext i
  have hh := congrArg (aeval (t i)) he
  simp only [map_sum,map_mul,map_prod,map_sub,aeval_C,aeval_X,map_zero,Algebra.algebraMap_self,
    RingHom.id_apply] at hh
  rw [sum_eq_single i] at hh
  · exact (mul_eq_zero.mp hh).resolve_right (prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (hi.ne (mem_erase.mp hj).1))
  · intro j _ hj
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,mem_univ i⟩) (sub_self (t i)),mul_zero]
  · simp

theorem pole_ne {t c : Label → F} (hi : Function.Injective t) (hc : c ≠ 0)
    {p : M} (hp : Transcendental F p) :
    ∑ i, algebraMap F M (c i) * (algebraMap F M (t i) - p)⁻¹ ≠ 0 := by
  intro he
  apply pole_numerator hi hc
  apply transcendental_iff_injective.mp hp
  simp only [map_sum,map_mul,map_prod,map_sub,aeval_C,aeval_X,map_zero]
  let f (i : Label) := algebraMap F M (t i) - p
  have hf (i : Label) : f i ≠ 0 := by
    intro hn
    rw [← sub_eq_zero.mp hn] at hp
    exact hp (isAlgebraic_algebraMap _)
  have hh := congrArg (fun z => z * ∏ i, f i) he
  dsimp only at hh
  rw [zero_mul,sum_mul] at hh
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hh
  rw [← mul_prod_erase univ f (mem_univ i),mul_assoc,← mul_assoc _ (f i) _]
  change _ = _ * ((f i)⁻¹ * f i * _)
  rw [inv_mul_cancel₀ (hf i),one_mul]

theorem annihilator_five (v : Fin 5 → Label → F) :
    ∃ c : Label → F, c ≠ 0 ∧ ∀ j, ∑ i, c i * v j i = 0 := by
  let f : (Label → F) →ₗ[F] (Fin 5 → F) :=
    { toFun := fun c j => ∑ i, c i * v j i
      map_add' := by intros; ext; simp [add_mul,sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_assoc,mul_sum] }
  have hk : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by simp [Label])
  obtain ⟨c,hc,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨c,hn,fun j => congrFun (LinearMap.mem_ker.mp hc) j⟩

end Septic
