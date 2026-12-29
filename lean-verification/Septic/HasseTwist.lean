import Septic.HasseDuality

/-! Записка 55. §3. Перенос действия группы на обе внешние степени и знак перестановки. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

noncomputable def act (k : Type) [Field k] (four : Bool) (g : Perm Label) :
    Exterior k four →ₗ[k] Exterior k four :=
  exteriorPower.map _ (permute k g)

theorem sign_inverse (k : Type) [Field k] (four : Bool) (g : Perm Label) :
    characterSign k four g⁻¹ = characterSign k four g := by
  rcases Int.units_eq_one_or g.sign with he|he <;> simp [characterSign,map_inv,he]

theorem act_dual (W : Skew k) (g : Perm Label) (four : Bool) :
    (act k four g).dualMap (dualize k four W) =
      characterSign k four g • dualize k four (pull k g W) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change dualize k four W (exteriorPower.map _ (permute k g)
      (exteriorPower.ιMulti k _ v)) =
    characterSign k four g * dualize k four (pull k g W) (exteriorPower.ιMulti k _ v)
  rw [exteriorPower.map_apply_ιMulti,dualize_apply,dualize_apply]
  exact (contraction_pull W g four (fun a => (v a).val)).trans (by rw [sign_inverse])

theorem dual_trace {E : Type} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    (f : E →ₗ[k] E) : LinearMap.trace k (Dual k E) f.dualMap = LinearMap.trace k E f := by
  let b := Module.finBasis k E
  rw [LinearMap.trace_eq_matrix_trace k b.dualBasis,LinearMap.trace_eq_matrix_trace k b]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,b.dualBasis_repr,
    b.dualBasis_apply,LinearMap.dualMap_apply]

variable [CharP k 17]

theorem twist_conjugate (k : Type) [Field k] [CharP k 17] (four : Bool) (g : Perm Label) :
    (act k four g).dualMap =
      (duality k four).conj (characterSign k four g • pull k g) := by
  apply LinearMap.ext
  intro F
  obtain ⟨W,rfl⟩ := (duality k four).surjective F
  simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,LinearMap.smul_apply,map_smul]
  exact act_dual W g four

theorem trace_act (k : Type) [Field k] [CharP k 17] (four : Bool) (g : Perm Label) :
    LinearMap.trace k _ (act k four g) = characterSign k four g *
      LinearMap.trace k _ (pull k g) := by
  letI := finite_exterior k four
  rw [← dual_trace,twist_conjugate,LinearMap.trace_conj',map_smul,smul_eq_mul]

noncomputable def twist (k : Type) [Field k] [CharP k 17] :
    Dual k (Exterior k false) ≃ₗ[k] Dual k (Exterior k true) :=
  (duality k false).symm.trans (duality k true)

theorem twist_action (F : Dual k (Exterior k false)) (g : Perm Label) :
    (act k true g).dualMap (twist k F) =
      (g.sign : k) • twist k ((act k false g).dualMap F) := by
  obtain ⟨W,rfl⟩ := (duality k false).surjective F
  have he (V : Skew k) : twist k (dualize k false V) = dualize k true V :=
    congrArg (duality k true) ((duality k false).symm_apply_apply V)
  change (act k true g).dualMap (twist k (dualize k false W)) =
    (g.sign : k) • twist k ((act k false g).dualMap (dualize k false W))
  rw [he,act_dual,act_dual,show characterSign k false g = 1 from rfl,one_smul,he]
  rfl


end Wedges

end Septic.HasseWitt
