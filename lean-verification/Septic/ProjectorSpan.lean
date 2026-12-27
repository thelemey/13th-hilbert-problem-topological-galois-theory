import Septic.Projector

/-! Записка 41, предложение 7. Независимость от выбора переносов
и идемпотентность именно на E-линейной оболочке рассматриваемых форм. -/
namespace Septic
open Module

variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra E M] [Algebra k M] [IsScalarTower k E M]
    [CharZero M] [Algebra.IsAlgebraic E M] (ht : Algebra.trdeg k E = 3)
    (ρ : A7 ≃* (M ≃ₐ[E] M)) (u : Triple)

noncomputable def orbitSpan (k : Type) [Field k] [Algebra k M] [Algebra k E]
    [IsScalarTower k E M] (ρ : A7 ≃* (M ≃ₐ[E] M)) (u : Triple) :
    Submodule E (Forms k M 3) :=
  Submodule.span E {w | ∃ y : Label → M, PermutesSeven ρ y ∧ w = wedge k (y ∘ u)}

variable {T S : (Fin 3 → Label) → Module.End E (Forms k M 3)}
    (hT : Transports ρ u T)

include ht hT

theorem projector_span {w : Forms k M 3} (hw : w ∈ orbitSpan k ρ u) :
    projector u T w ∈ orbitSpan k ρ u ∧
      projector u T (projector u T w) = projector u T w := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨y,hy,rfl⟩
    rw [projector_apply ht ρ u hT hy,projector_apply ht ρ u hT
      (PermutesSeven.center ρ hy),centerSeven_idem]
    exact ⟨Submodule.subset_span ⟨_,PermutesSeven.center ρ hy,rfl⟩,rfl⟩
  · simp
  · intro a b _ _ ha hb
    rw [map_add,map_add,ha.2,hb.2]
    exact ⟨(orbitSpan k ρ u).add_mem ha.1 hb.1,rfl⟩
  · intro c a _ ha
    rw [map_smul,map_smul,ha.2]
    exact ⟨(orbitSpan k ρ u).smul_mem _ ha.1,rfl⟩

theorem projector_independent (hS : Transports ρ u S)
    {w : Forms k M 3} (hw : w ∈ orbitSpan k ρ u) : projector u T w = projector u S w := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨y,hy,rfl⟩
    rw [projector_apply ht ρ u hT hy,projector_apply ht ρ u hS hy]
  · simp
  · intro a b _ _ ha hb
    rw [map_add,map_add,ha,hb]
  · intro c a _ ha
    rw [map_smul,map_smul,ha]

end Septic
