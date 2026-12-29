import Septic.TorusClosed
import Septic.SepticGroup

/-! Записка 57. §5. Полная группа A₇ над минимальным замкнутым полем при неразрешимости. -/
namespace Septic.Torus
open IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : PermutesSeven ρ x) (hi : Function.Injective x)

include hρ in
theorem no_intersection (hn : ¬ SolvableByTower K L) :
    closure K 2 ⊓ L.restrictScalars k = K := by
  refine le_antisymm ?_ (le_inf (Bounded.refl _ _).inside (base_le L))
  intro z hz
  obtain ⟨E,hE,he⟩ := mem_closure.mp hz.1
  by_contra hb
  obtain ⟨F,t,hf,hd⟩ := first_stage_drop (L:=L) (bounded_two.mp hE) hz.2 hb he
  exact hn ⟨_,t.snoc (solve_of_drop ρ x hρ t hf hd),le_sup_right⟩

def Witness (L : IntermediateField K Ω) (x : Label → L) (E : IntermediateField k Ω) : Prop :=
  K ≤ E ∧ ClosedAt E 2 ∧ E ⊓ L.restrictScalars k = K ∧
  IsGalois E (stageField L E) ∧
  ∃ π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E),
    PermutesSeven π (stageValue L E ∘ x)

include hρ in
theorem canonical_witness (hn : ¬ SolvableByTower K L) : Witness L x (closure K 2) := by
  have he : K ≤ closure K 2 := (Bounded.refl _ _).inside
  have hf := no_intersection ρ x hρ hn
  exact ⟨he,closed K 2,hf,stage_galois L he,stage_action ρ x hρ he hf⟩

omit [IsGalois K L] in
theorem Witness.obstruct (h : Witness L x E) (hi : Function.Injective x) :
    ¬ SolvableByTower K L := by
  obtain ⟨he,hc,_,_,π,hπ⟩ := h
  rintro ⟨F,ht,hf⟩
  have hl := (bounded_two.mpr ht).inside.trans (hc.least he)
  have hu : Function.Injective (stageValue L E ∘ x) :=
    fun i j he => hi (Subtype.ext (congrArg (fun w : stageField L E => w.val) he))
  exact label_outside π _ hπ hu 0 (hl (hf (x 0).property))

include hρ hi in
theorem witness_iff :
    ¬ SolvableByTower K L ↔ ∃ E, Witness L x E :=
  ⟨fun h => ⟨_,canonical_witness ρ x hρ h⟩,by rintro ⟨E,h⟩;exact h.obstruct _ hi⟩

theorem septic_witness [CharZero Ω] [IsAlgClosed Ω] {a b c : Ω} {y : Label → Ω}
    (ha : AlgebraicIndependent k ![a,b,c]) (hy : RootLabels a b c y)
    (ht : Algebra.trdeg k Ω = 3) :
    let B := orientedBase k a b c y
    let T := septicField k a b c y
    ¬ SolvableByTower B T ↔ Witness T (labelIn B y) (closure B 2) := by
  intro B T
  obtain ⟨_,hg,π,hπ⟩ := septic_group ha hy ht
  exact ⟨canonical_witness π _ hπ,fun h => h.obstruct _ (fun i j he =>
    hy.inj (congrArg Subtype.val he))⟩

end Septic.Torus
