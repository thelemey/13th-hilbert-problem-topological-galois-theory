import Septic.HasseProjection
import Septic.HasseLogarithmic

/-! Записка 55. §3. Переход от голоморфных точных форм к скалярам посредством δ при δt=t. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv
open scoped Classical
variable {M : Type} [Field M] {k : Type} [Field k] [Algebra k M] {d : Derivation k M M}
    {ρ : Perm Label →* (M ≃ₐ[k] M)} {W : Label → Label → M}
open KaehlerDifferential IntermediateField
open scoped KaehlerDifferential IntermediateField
variable [CharP M 17] [IsAlgClosed k] {t : M} {z : Label → M} (h : CurveField k M)

def InKernel (d : Derivation k M M) (W : Label → Label → M) :=
  ∀ i j, ∃ ω ∈ kernelSpace k M, d.liftKaehlerDifferential ω = W i j

omit [CharP M 17] [IsAlgClosed k] in
theorem InKernel.regular (hw : InKernel d W) (i j : Label) : RegularForm d (W i j) := by
  obtain ⟨ω,hω,he⟩ := hw i j
  rw [← he]
  exact (kernel_mem.mp hω).1 d

omit [CharP M 17] [IsAlgClosed k] in
theorem InKernel.exact (hw : InKernel d W) (i j : Label) : W i j ∈ Set.range d := by
  obtain ⟨ω,hω,he⟩ := hw i j
  obtain ⟨a,ha⟩ := (kernel_mem.mp hω).2
  exact ⟨a,by rw [← he,← ha,Derivation.liftKaehlerDifferential_comp_D]⟩

omit [CharP M 17] [IsAlgClosed k] in
theorem InKernel.add {Z : Label → Label → M} (hw : InKernel d W) (hz : InKernel d Z) :
    InKernel d (W + Z) := by
  intro i j
  obtain ⟨ω,hω,he⟩ := hw i j
  obtain ⟨η,hη,hf⟩ := hz i j
  exact ⟨ω+η,(kernelSpace k M).add_mem hω hη,by rw [map_add,he,hf];rfl⟩

include h
theorem action_evaluate (hn : t ∉ pBase k M) (hd : d t = t)
    (σ : M ≃ₐ[k] M) (hs : σ t = t) (ω : Ω[M⁄k]) :
    d.liftKaehlerDifferential (Monodromy.action σ ω) = σ (d.liftKaehlerDifferential ω) := by
  obtain ⟨u,hu⟩ := normalized_derivation h hn
  change d.liftKaehlerDifferential (Monodromy.push σ.toAlgHom ω) = _
  rw [normalized_evaluation h hu ω,Monodromy.push_pure,map_smul,map_smul,
    Derivation.liftKaehlerDifferential_comp_D,Derivation.liftKaehlerDifferential_comp_D,
    AlgEquiv.coe_algHom,hs,hd,smul_eq_mul,smul_eq_mul,map_mul,hs]

theorem evaluate_injective (hn : t ∉ pBase k M) (hd : d t = t) :
    Function.Injective d.liftKaehlerDifferential := by
  obtain ⟨u,hu⟩ := normalized_derivation h hn
  have ht : t ≠ 0 := by rintro rfl;exact hn (zero_mem _)
  intro ω η he
  apply test_one h hu
  rw [normalized_evaluation h hu ω,normalized_evaluation h hu η,map_smul,map_smul,
    Derivation.liftKaehlerDifferential_comp_D,hd,smul_eq_mul,smul_eq_mul] at he
  exact mul_right_cancel₀ ht he

theorem transport_kernel (hn : t ∉ pBase k M) (hd : d t = t)
    (hw : InKernel d W) (g : Perm Label) (hs : ρ g t = t) :
    InKernel d (transport ρ W g) := by
  intro i j
  obtain ⟨ω,hω,he⟩ := hw (g⁻¹ i) (g⁻¹ j)
  exact ⟨_,kernel_stable h (ρ g) hω,by rw [action_evaluate h hn hd _ hs,he];rfl⟩

end Septic.HasseWitt
