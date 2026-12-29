import Septic.FrobeniusNowhere
import Septic.FrobeniusLine

/-! Записка 54. §§4–5. Все регулярные формы на двойной модели порождены dt/w и убиваются Картье. -/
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

noncomputable def generatorForm (F : Type) [Field F] [Algebra F M] (t w : M) : Ω[M⁄F] :=
  w⁻¹ • D F M t

omit [CharP M 17] [IsAlgClosed F] in
theorem generator_value (d : Derivation F M M) (t w : M) :
    d.liftKaehlerDifferential (generatorForm F t w) = d t / w := by
  rw [generatorForm,map_smul,Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul,
    div_eq_mul_inv,mul_comm]

include h hw hc

theorem generator_in_kernel : generatorForm F t w ∈ kernelSpace F M := by
  refine kernel_mem.mpr ⟨?_,primitive t w,test_equal fun d => ?_⟩
  · intro d
    rw [generator_value]
    exact regular h d hw hc
  rw [generator_value,Derivation.liftKaehlerDifferential_comp_D,exact_differential d hw hc]

include ht hd

omit hc in
theorem generator_ne : generatorForm F t w ≠ 0 := by
  obtain ⟨δ,hδ⟩ := normalized_derivation h (short_separating h ht hd)
  intro he
  have hh := congrArg δ.liftKaehlerDifferential he
  rw [generator_value,hδ,map_zero] at hh
  exact div_ne_zero one_ne_zero hw hh

include hσ hs

theorem elliptic_space : holomorphicSpace F M = F ∙ generatorForm F t w := by
  obtain ⟨δ,hδ⟩ := normalized_derivation h (short_separating h ht hd)
  have hn := nonzero_at_one hδ
  have hu : δ t / w ≠ 0 := div_ne_zero (by rw [hδ];exact one_ne_zero) hw
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
    ((kernel_mem.mp (generator_in_kernel h hw hc)).1))
  intro ω hω
  have hr : RegularForm δ (δ.liftKaehlerDifferential ω) := (show Holomorphic ω from hω) δ
  obtain ⟨c,hc'⟩ := no_poles h (x:=δ.liftKaehlerDifferential ω / (δ t / w)) (by
    intro v hv
    rw [v.map_div]
    apply div_le_one_of_le₀ _ zero_le'
    rw [elliptic_unit h ht hd σ hσ hs hw hn hc hv]
    exact hr v hv)
  refine Submodule.mem_span_singleton.mpr ⟨c,test_one h hδ ?_⟩
  rw [← IsScalarTower.algebraMap_smul M,map_smul,generator_value,smul_eq_mul,hc',
    div_mul_cancel₀ _ hu]

theorem elliptic_genus : finrank F (holomorphicSpace F M) = 1 := by
  rw [elliptic_space h ht hd σ hσ hs hw hc,finrank_span_singleton (generator_ne h ht hd hw)]

theorem elliptic_kernel : kernelSpace F M = holomorphicSpace F M := by
  refine le_antisymm inf_le_left ?_
  rw [elliptic_space h ht hd σ hσ hs hw hc,Submodule.span_singleton_le_iff_mem]
  exact generator_in_kernel h hw hc

end Septic.Frobenius
