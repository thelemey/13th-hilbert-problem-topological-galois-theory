import Septic.RadicalStage
import Septic.RatioField

/-! Записка 43, §6. Если поле семи подкоренных выражений имеет
размерность не выше двух, само поле отношений и все его промежуточные
поля над E допускают образующий над теми же двумя параметрами. -/
namespace Septic
open IntermediateField

variable {B k E M T : Type} [Field B] [Field k] [Field E] [Field M] [Field T]
    [Algebra B M] [Algebra E M] [Algebra B T] [Algebra E T] [Algebra M T]
    [IsScalarTower B M T] [IsScalarTower E M T]
    {a : Label → M} {r : Label → T}

theorem ratio_generated (hg : GeneratedOver B E M) (ha : ∀ i, IsAlgebraic B (a i))
    (hr : RootRatios a r) (ht : adjoin M (Set.range r) = ⊤) :
    GeneratedOver B E T := by
  let S := adjoin E (algebraicClosure B T : Set T)
  apply eq_top_iff.mpr
  intro z _
  have hz : z ∈ adjoin M (Set.range r) := by rw [ht]; trivial
  refine adjoin_induction M (p := fun y _ => y ∈ S) ?_ hg.map_mem
    (fun _ _ _ _ hx hy => S.add_mem hx hy) (fun _ _ h => S.inv_mem h)
    (fun _ _ _ _ hx hy => S.mul_mem hx hy) hz
  rintro _ ⟨i,rfl⟩
  apply subset_adjoin E (algebraicClosure B T : Set T)
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [hr.2]
  have h := (algebraicClosure B M).div_mem (mem_algebraicClosure_iff.mpr (ha i))
    (mem_algebraicClosure_iff.mpr (ha 0))
  exact (mem_algebraicClosure_iff.mp h).algHom (IsScalarTower.toAlgHom B M T)

variable [Algebra k E] [Algebra k M] [IsScalarTower k E M] [IsGalois E M]

theorem ratio_parameters (π : A7 ≃* (M ≃ₐ[E] M))
    (hπ : PermutesSeven π a) (hi : Function.Injective a)
    (hd : Algebra.trdeg k (adjoin k (Set.range a)) < 3)
    (he : Algebra.trdeg k E = 3) :
    ∃ B : IntermediateField k E, Algebra.trdeg k B = 2 ∧ algebraicClosure B E = ⊥ ∧
      GeneratedOver B E M ∧ ∀ i, IsAlgebraic B (a i) := by
  let U := adjoin k (Set.range a)
  have hs : ∀ σ : M ≃ₐ[E] M, ∀ z ∈ U, σ z ∈ U := by
    intro σ z hz
    obtain ⟨g,rfl⟩ := π.surjective σ
    exact stable_values ((π g).restrictScalars k) g (hπ g) hz
  have ha := algebraic_over_intersection U hs (subset_adjoin k _ (Set.mem_range_self 0))
  obtain ⟨C,_,hc,hr,hz⟩ := surface_base _ ((trdeg_intersection_le E U).trans_lt hd) he ha
  have hn : NewAlgebraic C E M := ⟨a 0,orbit_outside π hπ hi 0,hz⟩
  refine ⟨C,hc,hr,(relative_full hr π hn).2.2.1,fun i => ?_⟩
  obtain ⟨g,hg⟩ := moveLabel 0 i
  rw [← hg,← hπ g 0]
  exact hz.algHom ((π g).restrictScalars C).toAlgHom

end Septic
