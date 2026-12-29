import Septic.FrobeniusNatural
import Septic.FrobeniusKernelAction

/-! Записка 54. §6. Действие A₇ и подпространство B(X) неподвижных тензоров. -/
namespace Septic.Frobenius
open Finset KaehlerDifferential
open scoped KaehlerDifferential Classical TensorProduct
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R] [IsAlgClosed k]
    (h : CurveField k R) (τ : A7 →* (R ≃ₐ[k] R))

noncomputable abbrev Coefficients (k R : Type) [Field k] [Field R] [Algebra k R] :=
  KForms k R ⊗[k] V k

noncomputable def tensorAction : A7 →* Module.End k (Coefficients k R) where
  toFun g := tensorMap (onKernel h (τ g)) g.val
  map_one' := by
    letI := (algebraMap k R).charP (algebraMap k R).injective 17
    rw [map_one,onKernel_one]
    apply LinearMap.ext
    intro t
    exact (tensor_fixed t LinearMap.id (1 : A7).val).mpr fun _ _ => rfl
  map_mul' g r := by
    letI := (algebraMap k R).charP (algebraMap k R).injective 17
    rw [map_mul,onKernel_comp]
    apply LinearMap.ext
    intro t
    exact tensorMap_comp t _ _ g.val r.val

noncomputable def invariantSpace : Submodule k (Coefficients k R) where
  carrier := {t | ∀ g, tensorAction h τ g t = t}
  zero_mem' g := map_zero _
  add_mem' hu hv g := by rw [map_add,hu g,hv g]
  smul_mem' a _ hu g := by rw [map_smul,hu g]

theorem invariant_iff (t : Coefficients k R) :
    t ∈ invariantSpace h τ ↔ ∀ g i j,
      onKernel h (τ g) (entries t i j) = entries t (g • i) (g • j) := by
  letI := (algebraMap k R).charP (algebraMap k R).injective 17
  exact forall_congr' fun g => tensor_fixed t (onKernel h (τ g)) g.val

variable {τ} {W : Label → Label → Ω[R⁄k]}

omit [CharP R 17] [IsAlgClosed k] in
theorem System.balanced (hs : System τ W) : Balanced hs.lift := by
  refine ⟨fun i j => Subtype.ext (hs.skew i j),?_⟩
  intro i
  apply Subtype.ext
  rw [sum_forget]
  exact hs.full_rows i

include h in
theorem System.realize (hs : System τ W) :
    ∃ t ∈ invariantSpace h τ, forgetKernel (entries t) = W := by
  letI := (algebraMap k R).charP (algebraMap k R).injective 17
  refine ⟨assemble k hs.lift,?_,?_⟩
  · rw [invariant_iff,entries_assemble hs.balanced]
    exact fun g i j => Subtype.ext (hs.equiv g i j)
  · rw [entries_assemble hs.balanced]
    rfl

end Septic.Frobenius
