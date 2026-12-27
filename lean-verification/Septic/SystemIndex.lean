import Septic.TraceSystem

/-! Записка 42, §2. Пространство решений системы и ядро следа на
константах из определения индекса изоморфны над полем констант. -/
namespace Septic
open Module IntermediateField

set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra k M] [Algebra E M]
    [CharZero E] [IsGalois E M] [FiniteDimensional E M]
    {δ : Derivation k E E} {d : Derivation k M M} (hd : ExtendsDerivation δ d)
    (A : IntermediateField E M)

local instance (priority := high) : SMul (constants δ) (intersection hd.field A) :=
  Algebra.toSMul

local instance (priority := high) : Module (constants δ) (intersection hd.field A) :=
  Algebra.toModule

noncomputable def traceEmbedding : LinearMap.ker (constantTrace hd A) →ₗ[constants δ]
    TraceFree E A where
  toFun z := ⟨constantInclusion hd A z.val,LinearMap.mem_ker.mpr
    (congrArg Subtype.val (LinearMap.mem_ker.mp z.property))⟩
  map_add' x y := Subtype.ext (map_add (constantInclusion hd A) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (constantInclusion hd A) c x.val)

theorem traceEmbedding_injective : Function.Injective (traceEmbedding hd A) :=
  fun _ _ he => Subtype.ext ((constantInclusion hd A).injective (congrArg Subtype.val he))

theorem traceEmbedding_range (z : TraceFree E A) :
    z ∈ Set.range (traceEmbedding hd A) ↔ d (z.val : M) = 0 := by
  constructor
  · rintro ⟨w,rfl⟩
    exact w.val.val.property
  · intro hz
    obtain ⟨w,hw,he⟩ := (directionIndex_spec hd A _).mp ⟨hz,z.property⟩
    exact ⟨⟨w,hw⟩,Subtype.ext he⟩

variable [Algebra k A] {η : Derivation k A A}
    (hη : ExtendsDerivation δ η) (hm : ExtendsDerivation η d)
    (v : Basis (Fin 6) E (TraceFree E A))
    {w : Fin 6 → TraceFree E A} (hw : ∀ i, (w i : A) = η (v i : A))

include hη hm hw in
theorem system_index :
    finrank (constants δ) (LinearMap.ker (system δ (connection v w))) = directionIndex hd A := by
  let f := (v.equivFun.toLinearMap.restrictScalars (constants δ)).comp (traceEmbedding hd A)
  have he (z : A) : η z = 0 ↔ d (z : M) = 0 := by
    change η z = 0 ↔ d (algebraMap A M z) = 0
    rw [hm z,map_eq_zero (algebraMap A M)]
  have hr : LinearMap.range f = LinearMap.ker (system δ (connection v w)) := by
    ext u
    rw [system_solution v hη hw,he,← traceEmbedding_range hd A]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z,(v.equivFun.symm_apply_apply _).symm⟩
    · rintro ⟨z,hz⟩
      exact ⟨z,(congrArg v.equivFun hz).trans (v.equivFun.apply_symm_apply _)⟩
  have hi : Function.Injective f := v.equivFun.injective.comp (traceEmbedding_injective hd A)
  rw [← hr]
  exact (LinearEquiv.ofInjective f hi).finrank_eq.symm

end Septic
