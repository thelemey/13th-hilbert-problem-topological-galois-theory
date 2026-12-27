import Septic.DerivativeEvaluation

/-! Записка 41, §10. Ядро проекции линейного отображения
по модулю плоскости. При инъективности оно измеряет пересечение. -/
namespace Septic
open Submodule

variable {E M V : Type} [Field E] [AddCommGroup V] [Module E V]

theorem quotient_ker_iff {W : Type} [AddCommGroup W] [Module E W]
    (J : V →ₗ[E] W) (U : Submodule E W) :
    LinearMap.ker (U.mkQ.comp J) ≠ ⊥ ↔ ∃ v, v ≠ 0 ∧ J v ∈ U := by
  rw [Submodule.ne_bot_iff]
  simp only [LinearMap.mem_ker,LinearMap.comp_apply,mkQ_apply,Quotient.mk_eq_zero,and_comm]

theorem quotient_ker_intersection {W : Type} [AddCommGroup W] [Module E W]
    (J : V →ₗ[E] W) (U : Submodule E W) (hi : Function.Injective J) :
    LinearMap.ker (U.mkQ.comp J) ≠ ⊥ ↔ LinearMap.range J ⊓ U ≠ ⊥ := by
  rw [quotient_ker_iff,Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v,hv,hm⟩
    exact ⟨J v,⟨⟨v,rfl⟩,hm⟩,fun h => hv (hi (h.trans (map_zero J).symm))⟩
  · rintro ⟨_,⟨⟨v,rfl⟩,hm⟩,hn⟩
    exact ⟨v,fun h => hn (h ▸ map_zero J),hm⟩

theorem quotient_ker_of_noninjective {W : Type} [AddCommGroup W] [Module E W]
    (J : V →ₗ[E] W) (U : Submodule E W) (hi : ¬ Function.Injective J) :
    LinearMap.ker (U.mkQ.comp J) ≠ ⊥ := by
  rw [Ne,LinearMap.ker_eq_bot]
  exact fun h => hi (fun _ _ he => h (congrArg U.mkQ he))

variable [Field M] [Algebra E M]

theorem mem_three_span (E : Type) [Field E] [Algebra E M] (a b c z : M) :
    z ∈ span E ({a,b,c} : Set M) ↔
      ∃ u v w : E, z = algebraMap E M u*a + algebraMap E M v*b + algebraMap E M w*c := by
  simp only [mem_span_insert,mem_span_singleton]
  constructor
  · rintro ⟨u,_,⟨v,_,⟨w,rfl⟩,rfl⟩,rfl⟩
    exact ⟨u,v,w,by simp only [Algebra.smul_def,add_assoc]⟩
  · rintro ⟨u,v,w,rfl⟩
    exact ⟨u,_,⟨v,_,⟨w,rfl⟩,rfl⟩,by simp only [Algebra.smul_def,add_assoc]⟩

end Septic
