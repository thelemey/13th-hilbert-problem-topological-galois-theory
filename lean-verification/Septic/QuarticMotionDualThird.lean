import Septic.QuarticMotionTransportExterior
import Septic.QuarticMotionDualLabels
import Septic.QuarticMotionThirdIrreducible

/-! Записка 62. §6. Действие на Λ³ двойственного пространства из исходной формулировки. -/
namespace Septic.QuarticMotion
open Finset Equiv Module Ninety.Hodge
open scoped Classical TensorProduct
variable {k : Type} [Field k]

abbrev DualThird (k : Type) [Field k] := ⋀[k]^3 (Dual k (ModConstants k Label))

noncomputable def standardDual (k : Type) [Field k] :
    Dual k (ModConstants k Label) ≃ₗ[k] standard k :=
  dualHyperplane k Label

noncomputable def identifyThird (k : Type) [Field k] : DualThird k ≃ₗ[k] Exterior k :=
  transportThird (standardDual k)

noncomputable def dualThirdAction (k : Type) [Field k] (p : Perm Label) :
    Module.End k (DualThird k) :=
  exteriorPower.map 3 (onCovectors k p)

theorem identify_action (p : Perm Label) (x : DualThird k) :
    identifyThird k (dualThirdAction k p x) = thirdAction k p (identifyThird k x) :=
  transport_intertwines (standardDual k) _ (Ninety.Hodge.permute k p)
    (fun f => Subtype.ext (relabel_dual p f)) x

theorem dual_third_product [CharZero k] (p : Perm Label) :
    ∃ Q : Polynomial ℤ, cycleProduct (multiplicities p) = (1 + Polynomial.X) * Q ∧
      LinearMap.trace k _ (dualThirdAction k p) = (Q.coeff 3 : k) := by
  have he : (identifyThird k).conj (dualThirdAction k p) = thirdAction k p := by
    apply LinearMap.ext
    intro w
    obtain ⟨x,rfl⟩ := (identifyThird k).surjective w
    simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,identify_action]
  rw [← LinearMap.trace_conj' _ (identifyThird k),he]
  exact third_product p

end Septic.QuarticMotion
