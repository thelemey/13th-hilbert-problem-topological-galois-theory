import Septic.IndependentPairs
import Septic.PencilComplete
import Septic.RankShift

/-! Записка 50. Лемма 2. Параметр всех особых форм при наличии невырожденного элемента пучка. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {U W A : Form M}
open Module Submodule Polynomial

theorem scale_det (a : M) (H : Form M) :
    determinant (a • H) = a^3 * determinant H := determinant_scale H a

theorem basis_forms (ht : Function.Injective t) (hu : Function.Injective u) (h : NoSix t u)
    (hU : U ∈ LinearMap.ker (conditions t u)) (hW : W ∈ LinearMap.ker (conditions t u))
    (h₀ : U ≠ 0) (h₁ : determinant U = 0) (hw : determinant W ≠ 0)
    (ha : A ∈ LinearMap.ker (conditions t u)) : ∃ a b : M, A = a • U + b • W := by
  have hn : W ∉ (M ∙ U : Submodule M (Form M)) := by
    intro he
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp he
    exact hw (by rw [scale_det,h₁,mul_zero])
  have he : ((M ∙ U) ⊔ (M ∙ W) : Submodule M (Form M)) = LinearMap.ker (conditions t u) := by
    apply Submodule.eq_of_le_of_finrank_eq (sup_le ((span_singleton_le_iff_mem ..).mpr hU)
      ((span_singleton_le_iff_mem ..).mpr hW))
    rw [rank_add_line hn,finrank_span_singleton h₀,pencil_dimension ht hu h]
  rw [← he,Submodule.mem_sup] at ha
  obtain ⟨x,hx,y,hy,rfl⟩ := ha
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hy
  exact ⟨a,b,rfl⟩

theorem singular_root (ht : Function.Injective t) (hu : Function.Injective u) (h : NoSix t u)
    (hU : U ∈ LinearMap.ker (conditions t u)) (hW : W ∈ LinearMap.ker (conditions t u))
    (h₀ : U ≠ 0) (h₁ : determinant U = 0) (hw : determinant W ≠ 0)
    (ha : A ∈ LinearMap.ker (conditions t u)) (hn : A ≠ 0) (he : determinant A = 0) :
    ∃ z : M, (cubic U W).eval z = 0 ∧ Scaled A (member U W z) := by
  obtain ⟨a,b,hab⟩ := basis_forms ht hu h hU hW h₀ h₁ hw ha
  have ha' : a ≠ 0 := by
    intro hz
    rw [hz,zero_smul,zero_add] at hab
    rw [hab,scale_det] at he
    have hz' : b = 0 := by
      by_contra hb
      exact mul_ne_zero (pow_ne_zero _ hb) hw he
    exact hn (by rw [hab,hz',zero_smul])
  have hs : A = a • member U W (b/a) := by
    rw [hab]
    funext i j
    change a*U i j+b*W i j = a*(U i j + b/a * W i j)
    rw [mul_add,← mul_assoc,mul_div_cancel₀ _ ha']
  refine ⟨b/a,?_,a,ha',fun i j => congrFun (congrFun hs i) j⟩
  rw [cubic_eval]
  rw [hs,scale_det] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ha')

end Septic.Descent
