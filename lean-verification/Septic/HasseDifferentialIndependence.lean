import Septic.HasseDifferentialModes
import Septic.GeneratorFamily

/-! Записка 55. §4. Независимость мономиальных форм над полем констант. -/
namespace Septic.HasseWitt
open Finset Equiv IntermediateField Module Pic Frobenius
open scoped Classical IntermediateField WithZero
variable {M k : Type} [Field M] [Field k] [Algebra k M] [CharP k 17] [IsAlgClosed k]
    {z : Label → M} {t : M} (m : Cover k t z)
    (σ : Perm Label ≃* (M ≃ₐ[k⟮t⟯] M)) (hσ : ∀ g i, σ g (z i) = z (g i))
open KaehlerDifferential
open scoped KaehlerDifferential
variable [CharP M 17] {w : Place k M} {d : Derivation k M M} (hd : d t = t)
    {ω : Ω[M⁄k]} (hw : Holomorphic ω)

namespace Interpolation

noncomputable def project (d : Derivation k M M) (z : Label → M) : Ω[M⁄k] →ₗ[k] M :=
  (delta z • d.liftKaehlerDifferential).restrictScalars k

noncomputable def vector (t : M) (z : Label → M) (q : Mode) : M :=
  t^q.2.val * mon z q.1

include m

omit [CharP M 17] [CharP k 17] [IsAlgClosed k] in
theorem level_independent (u : Index) :
    LinearIndependent k (fun j : Levels u => (parameter k t)^j.val) := by
  have ht : Transcendental k (parameter k t) := fun h => m.trans (h.algHom k⟮t⟯.val)
  let f : Levels u → Fin (21 - weight u) := fun j => ⟨j.val,(mem_Ico.mp j.property).2⟩
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg Fin.val he)
  exact (powers_independent ht _).comp f hi

omit [CharP M 17] in
theorem vector_independent : LinearIndependent k (vector t z) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc q
  let a (u : Index) : k⟮t⟯ := ∑ j : Levels u, c ⟨u,j⟩ • (parameter k t)^j.val
  have he : ∑ u, a u • mon z u = 0 := by
    rw [Fintype.sum_sigma] at hc
    refine Eq.trans (sum_congr rfl fun u _ => ?_) hc
    rw [Algebra.smul_def,show a u = _ from rfl,map_sum,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [Algebra.smul_def,map_mul,map_pow,← IsScalarTower.algebraMap_apply,Algebra.smul_def,mul_assoc]
    rfl
  exact Fintype.linearIndependent_iff.mp (level_independent m q.1) (fun j => c ⟨q.1,j⟩)
    (Fintype.linearIndependent_iff.mp (independent m) a he q.1) q.2

include hd

theorem project_injective : Function.Injective (project d z) := by
  intro a b he
  exact evaluate_injective m.properties.1 m.separating hd
    (mul_left_cancel₀ (delta_ne_zero m.roots.inj) he)

omit [CharP M 17] [CharP k 17] [IsAlgClosed k] in
theorem project_apply (q : Mode) : project d z (differential k t z q) = vector t z q := by
  change delta z * d.liftKaehlerDifferential _ = _
  rw [differential,map_smul,Derivation.liftKaehlerDifferential_comp_D,hd,smul_eq_mul,
    ← mul_assoc,mul_div_cancel₀ _ (delta_ne_zero m.roots.inj),term,vector]
  rw [mul_right_comm,← pow_succ,Nat.sub_add_cancel (mem_Ico.mp q.2.property).1]

omit [CharP M 17] in
theorem differential_independent : LinearIndependent k (differential k t z) := by
  have he : project d z ∘ differential k t z = vector t z := funext (project_apply m hd)
  exact LinearIndependent.of_comp (project d z) (by rw [he];exact vector_independent m)

end Interpolation

end Septic.HasseWitt
