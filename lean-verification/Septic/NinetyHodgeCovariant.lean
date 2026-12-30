import Septic.NinetyHodgeRealize

/-! Записка 52. §4. Спущенный столбец как явный эквивариантный линейный оператор в пространство сечений. -/
namespace Septic.Ninety
open Finset Matrix Module IntermediateField Pic
open scoped Classical IntermediateField WithZero
namespace Hodge
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s : M} {z : Label → M}

variable {B : Layers l s} {v : Row → M}

noncomputable def pair (hv : ∀ i, v i ∈ B.sections) : (Row → k) →ₗ[k] B.sections where
  toFun x := ∑ i, x i • (⟨v i,hv i⟩ : B.sections)
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum,MulAction.mul_smul]

theorem pair_apply (hv : ∀ i, v i ∈ B.sections) (x : Row → k) :
    (pair hv x).val = ∑ i, algebraMap k M (x i) * v i := by
  change B.sections.subtype (pair hv x) = _
  rw [show pair hv x = ∑ i, x i • (⟨v i,hv i⟩ : B.sections) from rfl,map_sum]
  simp only [map_smul,Submodule.subtype_apply,Algebra.smul_def]

theorem pair_ne (hv : ∀ i, v i ∈ B.sections) (h : v ≠ 0) : pair hv ≠ 0 := by
  intro he
  apply h
  funext i
  have hh := pair_apply hv (Pi.single i (1:k))
  rw [he] at hh
  simpa [Pi.single_apply] using hh.symm

theorem pair_translate (hv : ∀ i, v i ∈ B.sections)
    (ρ : (M ≃ₐ[k⟮s⟯] M) →* Matrix Row Row k) (hm : v ∈ descended ρ)
    (g : M ≃ₐ[k⟮s⟯] M) (x : Row → k) :
    g (pair hv x).val = (pair hv (x ᵥ* ρ g⁻¹)).val := by
  have hu (i : Row) : g (v i) = ∑ j, algebraMap k M (ρ g⁻¹ i j) * v j :=
    congrFun (action_fixed ρ hm g) i
  have ht (i : Row) : g (algebraMap k M (x i)) = algebraMap k M (x i) :=
    g.commutes (⟨_,k⟮s⟯.algebraMap_mem (x i)⟩ : k⟮s⟯)
  simp only [pair_apply,map_sum,map_mul,ht,hu,vecMul,dotProduct,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

end Hodge

end Septic.Ninety
