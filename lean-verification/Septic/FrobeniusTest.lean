import Septic.FrobeniusUnity
import Septic.NinetyLabels
import Septic.RootSlots

/-! Записка 54. §§2–3. Из нарушения условия (1) в поле одного корня получено согласованное разложение второго многочлена. -/
namespace Septic.Frobenius
open Polynomial Ninety IntermediateField
open scoped Classical IntermediateField
variable {E M : Type} [Field E] [Field M] [Algebra E M] [IsGalois E M]
    {x : Label → M} {i : Label} {w : M} {l s : E}
    (π : A7 ≃* (M ≃ₐ[E] M)) (hx : PermutesSeven π x) (hi : Function.Injective x)
    (hw : w ∈ E⟮x i⟯) (hn : w ∉ Set.range (algebraMap E M))
    (hf : Ninety.f (algebraMap E M l) w = algebraMap E M s)

include hx hi hw hn hf

theorem conjugates :
    ∃ W : Label → M, W i = w ∧ Function.Injective W ∧ PermutesSeven π W ∧
      sevenPolynomial W = poly (algebraMap E M l) (algebraMap E M s) := by
  obtain ⟨σ,hσ⟩ := slots_of_labels π hx hi i
  have he : σ i = E⟮x i⟯.val := by
    apply adjoin_algHom_ext E
    rintro a (rfl : a = x i)
    exact congrFun hσ i
  let W := slots σ (⟨w,hw⟩ : E⟮x i⟯)
  have hw' : W i = w := DFunLike.congr_fun he (⟨w,hw⟩ : E⟮x i⟯)
  have hπ : PermutesSeven π W := slots_permute π hx σ hσ _
  have ht : Function.Injective W := by
    by_contra ht
    have hu := collision (τ:=π.toMonoidHom) (z:=W) hπ ht
    letI := Finite.of_equiv A7 π.toEquiv
    letI := IsGalois.finiteDimensional_of_finite E M
    apply hn
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    obtain ⟨r,rfl⟩ := π.surjective g
    rw [← hw',hπ,hu (r • i) i]
  refine ⟨W,hw',ht,hπ,Ninety.factor ht ?_⟩
  intro j
  obtain ⟨g,hg⟩ := moveLabel i j
  have hh := congrArg (π g) hf
  rw [← hw'] at hh
  simpa only [Ninety.f,map_mul,map_sub,map_one,map_pow,AlgEquiv.commutes,hπ g i,hg] using hh

end Septic.Frobenius
