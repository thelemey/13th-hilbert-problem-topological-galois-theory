import Septic.Directions
import Septic.TwoParameters
import Septic.TowerCriterion

/-! Записки 39 и 42. Значение индекса не зависит от масштаба
дифференцирования. Критерий для всех подготовительных башен. -/
namespace Septic
open IntermediateField
open scoped IntermediateField

section Scale
variable {k E M : Type} [Field k] [Field E] [Field M]
    [Algebra k E] [Algebra k M] [Algebra E M]
    {δ : Derivation k E E} {d : Derivation k M M}

theorem ExtendsDerivation.smul (hd : ExtendsDerivation δ d) (a : E) :
    ExtendsDerivation (a • δ) (algebraMap E M a • d) := by
  intro b
  rw [Derivation.smul_apply,Derivation.smul_apply,hd b,smul_eq_mul,smul_eq_mul,map_mul]

theorem constants_smul (d : Derivation k M M) {a : M} (ha : a ≠ 0) :
    constants (a • d) = constants d := by
  ext x
  rw [mem_constants,mem_constants,Derivation.smul_apply,smul_eq_mul,mul_eq_zero,
    or_iff_right ha]

variable [IsGalois E M] [FiniteDimensional E M] [CharZero E]
    (ρ : A7 ≃* (M ≃ₐ[E] M))
include ρ in
theorem directionIndex_smul (hd : ExtendsDerivation δ d)
    (A : IntermediateField E M) {a : E} (ha : a ≠ 0) :
    directionIndex (hd.smul a) A = directionIndex hd A := by
  have he : NewConstant E (algebraMap E M a • d) ↔ NewConstant E d := by
    simp only [NewConstant,Derivation.smul_apply,smul_eq_mul,mul_eq_zero,
      or_iff_right ((map_ne_zero (algebraMap E M)).mpr ha)]
  by_cases hn : NewConstant E d
  · exact Nat.add_left_cancel ((directionIndex_full ρ (hd.smul a) A (he.mpr hn)).trans
      (directionIndex_full ρ hd A hn).symm)
  · rw [directionIndex_zero ρ _ A hn,directionIndex_zero ρ _ A (mt he.mp hn)]
end Scale

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}

/-- The existence of the Galois and finiteness instances is part of
the statement. Both will be obtained from the initial action. -/
def BadStage (L : IntermediateField K Ω) (E : IntermediateField k Ω) (x : L) : Prop :=
  ∃ (_ : IsGalois E (stageField L E)) (_ : FiniteDimensional E (stageField L E)),
    HasBadDirection k E⟮stageValue L E x⟯

variable [IsGalois K L] (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : ∀ g i, ρ g (x i) = x (g • i)) (hx : Function.Injective x)
    (hK : Algebra.trdeg k K = 3)

include hρ hx hK in
theorem bad_stage_iff (i : Label) (ht : Tower K E) (hi : E ⊓ L.restrictScalars k = K) :
    BadStage L E (x i) ↔ Drops k E (stageField L E) Ω := by
  haveI := stage_galois L ht.le
  obtain ⟨π,hπ⟩ := stage_action ρ x hρ ht.le hi
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E (stageField L E)
  let y := fun j => stageValue L E (x j)
  have hy : Function.Injective y := by
    intro a b he
    exact hx (Subtype.ext (congrArg (fun z : stageField L E => (z : Ω)) he))
  rw [drops_iff_compression π Ω,compression_iff_bad_direction π _
    (ht.trdeg.trans hK) (degree_seven π hπ hy i)]
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨inferInstance,inferInstance,h⟩⟩

include hρ hx hK in
theorem tower_iff_bad_stage (i : Label) :
    SolvableByTower K L ↔ ∃ E : IntermediateField k Ω, Tower K E ∧
      E ⊓ L.restrictScalars k = K ∧ BadStage L E (x i) := by
  constructor
  · intro hs
    obtain ⟨B,ht,hm⟩ := (solvable_iff_one_label ρ x hρ hx i).mp hs
    obtain ⟨E,t,hi,hd⟩ := first_stage_drop (L := L) ht (x i).property
      (label_outside ρ x hρ hx i) hm
    exact ⟨E,t,hi,(bad_stage_iff ρ x hρ hx hK i t hi).mpr hd⟩
  · rintro ⟨E,t,hi,hb⟩
    have hd := (bad_stage_iff ρ x hρ hx hK i t hi).mp hb
    exact ⟨_,t.snoc (solve_of_drop ρ x hρ t hi hd),le_sup_right⟩

end Septic
