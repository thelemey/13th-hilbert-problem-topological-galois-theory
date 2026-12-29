import Septic.FrobeniusEllipticGenus
import Septic.FrobeniusModelDegree
import Septic.StableAdjoin

/-! Записка 54. §§4–5. Инволюция действует знаком минус на всех регулярных формах двойной модели. -/
namespace Septic.Frobenius
open Finset Polynomial IntermediateField
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [IsAlgClosed F] [Field M] [CharP M 17] [Algebra F M]
    {x : M} {v : Valuation M ℤᵐ⁰}
open Module
variable {d : Derivation F M M} {t w : M} {a : F}
    (h : CurveField F M) (ht : Transcendental F t) (hd : finrank F⟮t⟯ M ≤ 2)
open KaehlerDifferential
open scoped KaehlerDifferential
variable (σ : M ≃ₐ[F] M) (hσ : σ t = t) (hs : σ w = -w) (hw : w ≠ 0)
    (hc : w^2 = cubic t)

include h ht hd hσ hs hw hc
theorem elliptic_action {ω : Ω[M⁄F]} (hr : Holomorphic ω) :
    Monodromy.action σ ω = -ω := by
  have hm : ω ∈ holomorphicSpace F M := hr
  rw [elliptic_space h ht hd σ hσ hs hw hc,Submodule.mem_span_singleton] at hm
  obtain ⟨c,rfl⟩ := hm
  rw [map_smul,← smul_neg]
  have he : Monodromy.action σ (generatorForm F t w) = -generatorForm F t w := by
    change Monodromy.push σ.toAlgHom _ = _
    rw [generatorForm,Monodromy.push_pure,AlgEquiv.coe_algHom,map_inv₀,hs,hσ,inv_neg,neg_smul]
  rw [he]

omit h ht hd hσ hs hw hc in
theorem on_pair_field {A : IntermediateField F M} (hA : ordered F t w = A)
    (ht : Transcendental F t) (hw : w ≠ 0) (hc : w^2 = cubic t)
    (μ : A ≃ₐ[F] A) (hn : ∀ a : A, (μ a).val = σ a)
    (ht' : σ t = t) (hw' : σ w = -w) :
    CurveField F A ∧ finrank F (holomorphicSpace F A) = 1 ∧
      kernelSpace F A = holomorphicSpace F A ∧
      ∀ ω : Ω[A⁄F], Holomorphic ω → Monodromy.action μ ω = -ω := by
  let T : A := ⟨t,by rw [← hA];exact subset_adjoin F _ (by simp)⟩
  let W : A := ⟨w,by rw [← hA];exact subset_adjoin F _ (by simp)⟩
  have hT : Transcendental F T := fun ha => ht (ha.algHom A.val)
  have hW : W ≠ 0 := fun he => hw (congrArg Subtype.val he)
  have hj : W^2 = cubic T := by
    apply A.val.injective
    simp only [cubic,map_pow,map_mul,map_sub,map_add,map_ofNat]
    exact hc
  obtain ⟨hf,hu⟩ := double_field hT hj (lift_pair hA)
  have hμ : μ T = T := Subtype.ext ((hn T).trans ht')
  have hν : μ W = -W := Subtype.ext ((hn W).trans hw')
  exact ⟨hf,elliptic_genus hf hT hu μ hμ hν hW hj,elliptic_kernel hf hT hu μ hμ hν hW hj,
    fun _ => elliptic_action hf hT hu μ hμ hν hW hj⟩

end Septic.Frobenius
