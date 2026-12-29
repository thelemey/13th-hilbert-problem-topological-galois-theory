import Septic.MonodromyDescent
import Septic.SevenRelations

/-! Записка 53. §8. Двойная транзитивность и отсутствие кривой внизу разделяют все относительные замыкания. -/
namespace Septic.Monodromy
open IntermediateField
open scoped Classical IntermediateField
variable {k X : Type} [Field k] [Field X] [Algebra k X]
    {Γ : Type} [Group Γ] [Finite Γ] {C : IntermediateField k X}
    (ρ : A7 →* (X ≃ₐ[k] X)) (σ : Γ →* (X ≃ₐ[k] X))
open MulAction
variable {ρ σ} {ι : Type} [MulAction Γ ι] {y : ι → C →ₐ[k] X} {i j : ι}

variable (hy : ∀ g i a, σ g (y i a) = y (g • i) a)
include hy

omit [Finite Γ] in
theorem map_hull (g : Γ) (i : ι) (x) (hx : x ∈ closedImage (y i)) :
    σ g x ∈ closedImage (y (g • i)) := by
  apply hull_map (C:=(y i).fieldRange) (B:=(y (g • i)).fieldRange) (σ g) _ hx
  rintro _ ⟨a,rfl⟩
  exact ⟨a,(hy g i a).symm⟩

omit [Finite Γ] in
theorem map_hull_iff (g : Γ) (i : ι) (x) :
    σ g x ∈ closedImage (y (g • i)) ↔ x ∈ closedImage (y i) := by
  refine ⟨fun h => ?_,map_hull hy g i x⟩
  have hh := map_hull hy g⁻¹ (g • i) _ h
  rw [inv_smul_smul,← AlgEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one,AlgEquiv.one_apply] at hh
  exact hh

omit [Finite Γ] in
theorem hull_pair (ht : IsMultiplyPretransitive Γ ι 2)
    (hij : i ≠ j) (he : closedImage (y i) = closedImage (y j)) (a b : ι) :
    closedImage (y a) = closedImage (y b) := by
  by_cases hab : a = b
  · rw [hab]
  obtain ⟨g,rfl,rfl⟩ := is_two_pretransitive_iff.mp ht hij hab
  ext x
  obtain ⟨x,rfl⟩ := (σ g).surjective x
  rw [map_hull_iff hy,map_hull_iff hy,he]

theorem hull_separation (ht : IsMultiplyPretransitive Γ ι 2)
    (h : FaithfulCurve ρ C) (hf : (⊤ : IntermediateField k X).FG)
    (hc : ∀ g r x, ρ g (σ r x) = σ r (ρ g x))
    (hn : ∀ B, FaithfulCurve ρ B → ¬ B ≤ below σ ⊤)
    (o : ι) (ho : y o = C.val) (hij : i ≠ j) :
    closedImage (y i) ≠ closedImage (y j) := by
  intro he
  have hm : (⊤ : Subgroup Γ) ≤ preserves σ (hull C) := by
    intro g _ x hx
    have hh := hull_pair hy ht hij he (g • o) o
    rw [ho,closure_val] at hh
    rw [← hh]
    exact map_hull hy g o x (by rw [ho,closure_val];exact hx)
  exact hn _ (below_curve ρ σ ⊤ (h.hull_curve hf) hm hc) inf_le_right

omit hy [Finite Γ] in
theorem orbit_maps [IsPretransitive Γ ι] (o : ι) (hj : C ≤ below σ (stabilizer Γ o)) :
    ∃ y : ι → C →ₐ[k] X, y o = C.val ∧ ∀ g i a, σ g (y i a) = y (g • i) a := by
  choose t ht using (fun i => exists_smul_eq Γ o i)
  have he (r g : Γ) (a : C) (hh : r • o = g • o) : σ r a.val = σ g a.val := by
    have h₀ : g⁻¹*r ∈ stabilizer Γ o := by
      rw [mem_stabilizer_iff,mul_smul,hh,inv_smul_smul]
    have hh' := (le_below σ).mp hj h₀ _ a.property
    apply (σ g⁻¹).injective
    rw [← AlgEquiv.mul_apply,← map_mul,hh',← AlgEquiv.mul_apply,← map_mul,inv_mul_cancel,
      map_one,AlgEquiv.one_apply]
  refine ⟨fun i => (σ (t i)).toAlgHom.comp C.val,?_,?_⟩
  · apply AlgHom.ext
    intro a
    exact (he (t o) 1 a (by rw [ht,one_smul])).trans (by rw [map_one];rfl)
  · intro g i a
    change σ g (σ (t i) a.val) = σ (t (g • i)) a.val
    rw [← AlgEquiv.mul_apply,← map_mul]
    exact he _ _ _ (by rw [mul_smul,ht,ht])

end Septic.Monodromy
