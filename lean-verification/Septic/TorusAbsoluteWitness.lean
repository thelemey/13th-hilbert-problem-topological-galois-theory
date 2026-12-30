import Septic.TorusCocycleWitness

/-! Записка 57. §5. Построение абсолютного класса над полем уровня d в алгебраическом замыкании поля коэффициентов. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {x : Label → Ω} {K : IntermediateField k Ω} {d : ℕ}

def HasAbsoluteClass (k : Type) [Field k] (G : Type) [Group G] (d : ℕ) : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (Q : IntermediateField k M),
    IsAlgClosure Q M ∧ ClosedAt Q d ∧ Nontrivial (HOne Q M G)

theorem absolute_base [CharZero Ω] [IsAlgClosed Ω] (ha : Algebra.IsAlgebraic K Ω)
    (hc : ClosedAt K d) (hf : FiniteCharacter K Ω A7) : HasAbsoluteClass k A7 d := by
  letI : IsAlgClosure K Ω := ⟨inferInstance,ha⟩
  exact ⟨Ω,inferInstance,inferInstance,K,inferInstance,hc,hOne_finite.mpr hf⟩

theorem absolute_witness [CharZero Ω] [IsAlgClosed Ω] (hi : Function.Injective x) (hd : 1 ≤ d)
    (hn : ¬ SplitsAt (unorderedField k x) x d) : HasAbsoluteClass k A7 d := by
  let B := unorderedField k x
  let L := algebraicClosure B Ω
  let M := L.restrictScalars k
  let z (i) : M := ⟨x i,mem_algebraicClosure_iff.mpr (unordered_algebraic k x i)⟩
  let A := unorderedField k z
  let Q := closure A d
  have he : A.map M.val = B := unordered_map M.val z
  have ha : Algebra.IsAlgebraic Q M := by
    refine ⟨fun y => ?_⟩
    apply (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom Q M Ω)
      (IsScalarTower.toAlgHom Q M Ω).injective).mp
    have hh : IsAlgebraic B (y.val : Ω) := mem_algebraicClosure_iff.mp y.property
    refine transport_algebraic (RingHom.id Ω) (fun b : B => ?_) hh
    have hb : b.val ∈ A.map M.val := by rw [he];exact b.property
    obtain ⟨a,ha,he⟩ := hb
    exact (show IsAlgebraic Q b.val by
      rw [← he]
      exact isAlgebraic_algebraMap (⟨a,(Bounded.refl A d).inside ha⟩ : Q))
  letI : IsAlgClosed M := (algebraicClosure.isAlgClosure B Ω).isAlgClosed
  have hz : Function.Injective z := fun i j h => hi (congrArg Subtype.val h)
  refine absolute_base ha (closed A d) (closed_character hz hd ?_)
  rintro ⟨E,⟨u,hu,hr⟩,hm⟩
  have ht := hr.map M.val
  rw [unordered_map] at ht
  exact hn ⟨_,⟨u,hu,ht⟩,fun i => ⟨_,hm i,rfl⟩⟩

end Septic.Torus
