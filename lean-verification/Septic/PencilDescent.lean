import Septic.MappedPencil
import Mathlib.FieldTheory.Galois.Infinite

/-! Записка 47. Сопряжённые пары определяют обе нормированные
матрицы и восьмую точку над полем этапа. -/
namespace Septic.Diagram
open IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {E : IntermediateField k Ω}
    {x t : Label → Ω} {U W : Form Ω} {z : Row Ω}

def ConjugatePairs (E : IntermediateField k Ω) (x t : Label → Ω) : Prop :=
  ∀ σ : Ω ≃ₐ[E] Ω, ∃ e : Equiv.Perm Label, (∀ i, σ (x i) = x (e i)) ∧
    ∀ i, σ (t i) = t (e i)

theorem mem_of_invariant [IsGalois E Ω] {u : Ω} (h : ∀ σ : Ω ≃ₐ[E] Ω, σ u = u) :
    u ∈ E := by
  have hm : u ∈ fixedField (⊤ : Subgroup (Ω ≃ₐ[E] Ω)) :=
    (mem_fixedField_iff _ _).mpr (fun σ _ => h σ)
  rw [InfiniteGalois.fixedField_bot] at hm
  obtain ⟨v,rfl⟩ := mem_bot.mp hm
  exact v.property

theorem Fits.reindex {A : Form Ω} {a b : Ω} (e : Equiv.Perm Label)
    (h : Fits (x ∘ e) (t ∘ e) a b A) : Fits x t a b A := by
  refine ⟨h.first,h.second,fun i => ?_⟩
  simpa using h.points (e.symm i)

theorem RegularPencil.fixed_pairs (h : RegularPencil x t U W z)
    (hc : ConjugatePairs E x t) (σ : Ω ≃ₐ[E] Ω) :
    mapForm σ.toRingEquiv.toRingHom U = U ∧ mapForm σ.toRingEquiv.toRingHom W = W := by
  obtain ⟨e,he,hf⟩ := hc σ
  let φ := σ.toRingEquiv.toRingHom
  have hx : φ ∘ x = x ∘ e := funext he
  have ht : φ ∘ t = t ∘ e := funext hf
  have hl := h.left.map φ
  have hr := h.right.map φ
  rw [hx,ht,map_one,map_zero] at hl hr
  have hu := isUnit_iff_ne_zero.mpr h.rank
  exact ⟨(hl.reindex e).unique h.left hu,(hr.reindex e).unique h.right hu⟩

theorem RegularPencil.descend [IsGalois E Ω] (h : RegularPencil x t U W z)
    (hc : ConjugatePairs E x t) :
    (∀ i j, U i j ∈ E) ∧ (∀ i j, W i j ∈ E) ∧ residualX U W ∈ E ∧ residualY U W ∈ E := by
  refine ⟨fun i j => mem_of_invariant (fun σ => congrFun
    (congrFun (h.fixed_pairs hc σ).1 i) j),fun i j => mem_of_invariant (fun σ => congrFun
    (congrFun (h.fixed_pairs hc σ).2 i) j),mem_of_invariant ?_,mem_of_invariant ?_⟩
  · intro σ
    change σ.toRingEquiv.toRingHom (residualX U W) = _
    rw [map_residual,(h.fixed_pairs hc σ).1,(h.fixed_pairs hc σ).2]
  · intro σ
    let φ := σ.toRingEquiv.toRingHom
    have hu : mapForm φ U = U := (h.fixed_pairs hc σ).1
    have hw : mapForm φ W = W := (h.fixed_pairs hc σ).2
    have he (A : Form Ω) (ha : mapForm φ A = A) (i j) : φ (A i j) = A i j :=
      congrFun (congrFun ha i) j
    have hr : φ (residualX U W) = residualX U W := by rw [map_residual,hu,hw]
    change φ (residualY U W) = _
    simp [residualY,residualNormal,normal,specialize,quad,transpose,hr,he U hu,he W hw]

end Septic.Diagram
