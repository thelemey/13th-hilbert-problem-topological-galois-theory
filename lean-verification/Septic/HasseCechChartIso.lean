import Septic.HasseCechComplex

/-! Записка 55. §3. Перенос изоморфизма и соотношений полулинейных операторов на фактор. -/
namespace Septic.HasseWitt
open Finset Equiv Module
open scoped Classical
variable {k E D : Type} [Field k] [AddCommGroup E] [AddCommGroup D] [Module k E] [Module k D]

namespace Cech

namespace Charts

variable {A : Charts k E} {B : Charts k D}
    (T : E ≃ₗ[k] D) (h : A.Respects B T.toLinearMap) (i : B.Respects A T.symm.toLinearMap)

def quotientIso : A.Coh ≃ₗ[k] B.Coh where
  __ := h.coh
  invFun := i.coh
  left_inv x := by
    obtain ⟨y,rfl⟩ := A.onto x
    exact congrArg A.classOf (Subtype.ext (T.symm_apply_apply y.val))
  right_inv x := by
    obtain ⟨y,rfl⟩ := B.onto x
    exact congrArg B.classOf (Subtype.ext (T.apply_symm_apply y.val))

variable {τ : k →+* k} {F : E →ₛₗ[τ] E} {G : D →ₛₗ[τ] D}
    (f : A.Respects A F) (g : B.Respects B G)

theorem quotient_commutes (he : ∀ x, T (F x) = G (T x)) (x : A.Coh) :
    quotientIso T h i (f.coh x) = g.coh (quotientIso T h i x) := by
  obtain ⟨y,rfl⟩ := A.onto x
  exact congrArg B.classOf (Subtype.ext (he y.val))

theorem quotient_twists (a : k) (he : ∀ x, T (F x) = a • G (T x)) (x : A.Coh) :
    quotientIso T h i (f.coh x) = a • g.coh (quotientIso T h i x) := by
  obtain ⟨y,rfl⟩ := A.onto x
  change B.classOf (h.onOverlap (f.onOverlap y)) = a • B.classOf (g.onOverlap (h.onOverlap y))
  rw [← map_smul]
  exact congrArg B.classOf (Subtype.ext (he y.val))

end Charts


end Cech

end Septic.HasseWitt
