import Septic.FrobeniusKernel
import Septic.FrobeniusCartierSystem

/-! Записка 54. §6. Действие на ядре Картье и системы с коэффициентами в этом ядре. -/
namespace Septic.Frobenius
open Finset KaehlerDifferential
open scoped KaehlerDifferential Classical TensorProduct
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R] [IsAlgClosed k]
    (h : CurveField k R) (τ : A7 →* (R ≃ₐ[k] R))

noncomputable abbrev KForms (k R : Type) [Field k] [Field R] [Algebra k R] :=
  ↥(kernelSpace k R)

noncomputable def onKernel (σ : R ≃ₐ[k] R) : KForms k R →ₗ[k] KForms k R :=
  (Monodromy.action σ).toLinearMap.restrict fun _ hw => kernel_stable h σ hw

include h in
theorem onKernel_comp (σ ρ : R ≃ₐ[k] R) :
    onKernel h (σ * ρ) = (onKernel h σ).comp (onKernel h ρ) := by
  apply LinearMap.ext
  intro ω
  apply Subtype.ext
  change Monodromy.push (σ.toAlgHom.comp ρ.toAlgHom) ω.val =
    (Monodromy.push σ.toAlgHom).comp (Monodromy.push ρ.toAlgHom) ω.val
  rw [Monodromy.push_comp]

include h in
theorem onKernel_one : onKernel h (1 : R ≃ₐ[k] R) = LinearMap.id := by
  apply LinearMap.ext
  intro ω
  apply Subtype.ext
  change Monodromy.push (AlgHom.id k R) ω.val = ω.val
  rw [Monodromy.push_id,LinearMap.id_apply]

noncomputable def forgetKernel (w : Label → Label → KForms k R) : Label → Label → Ω[R⁄k] :=
  fun i j => (w i j).val

omit [CharP R 17] [IsAlgClosed k] in
theorem forget_zero (w : Label → Label → KForms k R) :
    forgetKernel w = 0 ↔ w = 0 := by
  constructor
  · intro he
    funext i j
    exact Subtype.ext (congrFun (congrFun he i) j)
  · rintro rfl
    rfl

variable {τ} {W : Label → Label → Ω[R⁄k]}

noncomputable def System.lift (hs : System τ W) : Label → Label → KForms k R :=
  fun i j => ⟨W i j,kernel_mem.mpr ⟨hs.regular i j,hs.exactForm i j⟩⟩

omit [CharP R 17] [IsAlgClosed k] in
theorem System.full_rows (hs : System τ W) (i : Label) : ∑ j, W i j = 0 := by
  rw [← add_sum_erase _ _ (mem_univ i),hs.diag,hs.rows,add_zero]

omit [CharP R 17] [IsAlgClosed k] in
theorem sum_forget (w : Label → KForms k R) :
    (∑ j, w j).val = ∑ j, (w j).val := map_sum (kernelSpace k R).subtype w univ

end Septic.Frobenius
