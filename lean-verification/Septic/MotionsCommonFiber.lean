import Septic.MotionsCommonExponent

/-! Записка 61. §4. В общем слое пары P(z), Q(1/z) степень z с общим показателем постоянна. -/
namespace Septic.Motions
open Polynomial IntermediateField Module
open scoped Classical IntermediateField
variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]
    {P Q : M[X]} {z u t b : Ω} {n d : ℕ}
variable {k : Type} [Field k] [Algebra k M] {m : ℕ} {f : M[X]}
variable {x : Fin n → Ω}
variable {D : Derivation k M M}

theorem power_fiber (ht : Transcendental M z) (hu : u ≠ 0)
    (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree)
    (he : aeval z P = aeval u P) (hf : aeval z⁻¹ Q = aeval u⁻¹ Q) :
    u^(commonExp P Q) = z^(commonExp P Q) := by
  have hz : z ≠ 0 := fun h => ht (h.symm ▸ isAlgebraic_zero)
  let T := algebraicClosure M Ω
  let c : T := ⟨u/z,mem_algebraicClosure_iff.mpr (ratio_algebraic hz hu hp hq he hf)⟩
  let j := algebraMap M T
  have hu' : algebraMap T Ω c * z = u := div_mul_cancel₀ _ hz
  have hm (r : M[X]) (v : Ω) : aeval v (r.map j) = aeval v r := by
    rw [aeval_def,eval₂_map,aeval_def]
    exact congrArg (fun a => eval₂ a v r) (IsScalarTower.algebraMap_eq M T Ω).symm
  have hc : c^commonExp (P.map j) (Q.map j) = 1 :=
    scale_common ht.algebraicClosure (by rw [hu',hm,hm,he]) (by rw [hu',hm,hm,hf])
  have hs (r : M[X]) : (r.map j).support = r.support := by
    ext i
    rw [mem_support_iff,mem_support_iff,coeff_map,map_ne_zero_iff j j.injective]
  rw [commonExp,hs,hs] at hc
  change c^(commonExp P Q) = 1 at hc
  rw [← hu',mul_pow,← map_pow,hc,map_one,one_mul]

theorem power_in_joint [CharZero Ω] [IsAlgClosed Ω] (ht : Transcendental M z)
    (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree) :
    z^(commonExp P Q) ∈ M⟮aeval z P,aeval z⁻¹ Q⟯ := by
  let K := M⟮aeval z P,aeval z⁻¹ Q⟯
  have hz : z ≠ 0 := fun e => ht (e.symm ▸ isAlgebraic_zero)
  apply Descent.fixed_over
  intro σ
  rw [map_pow]
  apply power_fiber ht ((_root_.map_ne_zero _).mpr hz) hp hq
  · refine (σ.commutes (⟨_,mem_adjoin_pair_left M _ _⟩ : K)).symm.trans ?_
    exact (aeval_algHom_apply (σ.restrictScalars M) z P).symm
  rw [← map_inv₀]
  refine (σ.commutes (⟨_,mem_adjoin_pair_right M _ _⟩ : K)).symm.trans ?_
  exact (aeval_algHom_apply (σ.restrictScalars M) z⁻¹ Q).symm

end Septic.Motions
