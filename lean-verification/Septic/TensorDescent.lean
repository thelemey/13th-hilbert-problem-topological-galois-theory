import Septic.FiniteGeneration
import Mathlib.FieldTheory.LinearDisjoint

/-! Записка 39, §§2–3. Спуск конечной порождённости по уравнениям
в тензорном произведении. Равенство двух образов элемента
обнаруживает принадлежность полю скаляров. -/
namespace Septic
open IntermediateField
open scoped TensorProduct IntermediateField

theorem finite_relations {ι T : Type} [CommRing T] [IsNoetherianRing T] (f : ι → T) :
    ∃ s : Set ι, s.Finite ∧ ∀ I : Ideal T, (∀ a ∈ s, f a ∈ I) → ∀ a, f a ∈ I := by
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := T)
    (Set.range f)).mp (IsNoetherian.noetherian _)
  have hx : ∀ x : t, ∃ i, f i = x := fun x => ht x.property
  choose g hg using hx
  refine ⟨Set.range g,Set.finite_range g,?_⟩
  intro I h a
  have hm : Ideal.span (Set.range f) ≤ I := by
    change Submodule.span T (Set.range f) ≤ I
    rw [he]
    apply Submodule.span_le.mpr
    intro x hxt
    have he' : f (g ⟨x,hxt⟩) = x := hg ⟨x,hxt⟩
    rw [← he']
    exact h _ (Set.mem_range_self _)
  exact hm (Ideal.subset_span (Set.mem_range_self a))

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem tensor_equalizer (D : IntermediateField k E) (x : E) :
    x ⊗ₜ[D] (1 : E) = 1 ⊗ₜ[D] x ↔ x ∈ D := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (Algebra.linearMap D E).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap D E).injective)
    have ho : p 1 = 1 := by
      have hh := DFunLike.congr_fun hp (1 : D)
      simpa using hh
    have he := congrArg (TensorProduct.lid D E) (congrArg (p.rTensor E) h)
    rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,TensorProduct.lid_tmul,
      TensorProduct.lid_tmul,ho,one_smul,Algebra.smul_def,mul_one] at he
    exact he ▸ (p x).property
  · intro hx
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul (A := E) (B := E) (⟨x,hx⟩ : D)

variable (R : Subalgebra k E) (D : IntermediateField k E)

noncomputable def tensorProjection : E ⊗[k] R →ₐ[E] E ⊗[D] E :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    (((Algebra.TensorProduct.includeRight : E →ₐ[D] E ⊗[D] E).restrictScalars k).comp R.val)
    (fun _ _ => Commute.all _ _)

theorem tensorProjection_tmul (x : E) (y : R) :
    tensorProjection R D (x ⊗ₜ[k] y) = x ⊗ₜ[D] (y : E) := by
  change (x ⊗ₜ[D] (1 : E)) * (1 ⊗ₜ[D] (y : E)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem relation_vanishes (x : E) (a b : R) (hb : (b : E) ≠ 0)
    (hx : x * (b : E) = a) :
    tensorProjection R D (x ⊗ₜ[k] b - 1 ⊗ₜ[k] a) = 0 ↔ x ∈ D := by
  rw [map_sub,tensorProjection_tmul,tensorProjection_tmul,sub_eq_zero,← hx,
    ← tensor_equalizer]
  constructor
  · intro he
    have hh := congrArg (· * ((1 : E) ⊗ₜ[D] (b : E)⁻¹)) he
    simpa only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,mul_assoc,mul_inv_cancel₀ hb] using hh
  · intro he
    have hh := congrArg (· * ((1 : E) ⊗ₜ[D] (b : E))) he
    simpa only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] using hh

end Septic
