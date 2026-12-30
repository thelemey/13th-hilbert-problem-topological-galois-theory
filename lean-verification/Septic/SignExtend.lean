import Septic.SignFullTable
import Septic.CurveWitness
import Septic.CurveTransport
import Septic.ProductInside
import Septic.DiagonalModel

/-! Записка 48, §8. Одно произвольное конечное расширение.
Поле диагонали используется без требования допустимости шага. -/
namespace Septic.SignFraction
open IntermediateField Curve Module
open scoped IntermediateField

variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L]

set_option synthInstance.maxHeartbeats 120000

theorem auxiliary_curve (E : Type) [Field E] [Algebra k E]
    (hf : (⊤ : IntermediateField k E).FG) (ht : Algebra.trdeg k E = 3) :
    ∃ C : IntermediateField k E, Algebra.trdeg k C = 1 ∧ algebraicClosure C E = ⊥ ∧
      HasAction C ∧ ∃ h : E, Transcendental C h := by
  haveI : Algebra.Transcendental k E := by
    rw [Algebra.transcendental_iff_not_isAlgebraic]
    intro ha
    have hh := trdeg_eq_zero_iff.mpr ha
    rw [ht] at hh
    norm_num at hh
  obtain ⟨x,hx⟩ := Algebra.Transcendental.transcendental (R := k) (A := E)
  let A := k⟮x⟯
  let D := algebraicClosure A E
  let C := D.restrictScalars k
  letI : FiniteDimensional A D := finite_constants (fg_over A hf)
  have hd : Algebra.trdeg k C = 1 :=
    (closure_dimension k (C := A) (E := E)).trans (trdeg_trans_simple hx)
  haveI : Algebra.Transcendental C E := by
    rw [Algebra.transcendental_iff_not_isAlgebraic]
    intro ha
    have hh := trdeg_add_eq k C (A := E)
    rw [hd,trdeg_eq_zero_iff.mpr ha,add_zero,ht] at hh
    norm_num at hh
  exact ⟨C,hd,algebraicClosure.algebraicClosure_eq_bot A E,
    action_over_curve (C := D) hx,
    Algebra.Transcendental.transcendental (R := C) (A := E)⟩

omit [CharZero k] [IsAlgClosed k] in
theorem finite_trdeg {E M : Type} [Field E] [Field M] [Algebra k E]
    [Algebra k M] [Algebra E M] [IsScalarTower k E M] [FiniteDimensional E M]
    (he : Algebra.trdeg k E = 3) : Algebra.trdeg k M = 3 := by
  rw [← trdeg_add_eq k E, trdeg_eq_zero (R := E), add_zero,he]

set_option maxHeartbeats 750000 in
theorem diagonal_inside {C E M W : Type} [Field C] [Field E] [Field M] [Field W]
    [CharZero C] [Algebra C E] [Algebra C M] [Algebra C W] [Algebra E M]
    [Algebra E W] [Algebra M W] [IsScalarTower C E M] [IsScalarTower C M W]
    [IsScalarTower E M W] [IsGalois E M] [IsAlgClosed W]
    (ρ : A7 ≃* (M ≃ₐ[E] M))
    (hr : algebraicClosure C M = ⊥) (ha : HasAction C) :
    ∃ R : IntermediateField E W, FiniteDimensional E R ∧
      (∀ a : M, algebraMap M W a ∈ R → a ∈ Set.range (algebraMap E M)) ∧
      ∃ z : W, z ∉ R ∧ IsAlgebraic C z ∧
      ∀ (U : IntermediateField R W), (∀ a : M, algebraMap M W a ∈ U) → z ∈ U := by
  letI := Finite.of_equiv A7 ρ.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  obtain ⟨D,_,_,_,β,hβ⟩ := ha
  obtain ⟨T,e,_,_⟩ := tensor_inside hr (IsAlgClosed.lift : D →ₐ[C] W)
  obtain ⟨B,hb,hi,hg,_,_,z,hz,hz'⟩ := diagonal_model e ρ β hβ
  letI : FiniteDimensional E B := finite_of_finrank_pos (by rw [hb]; exact finrank_pos)
  letI : IsScalarTower E T W := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply E M W,IsScalarTower.algebraMap_apply E M T,
      IsScalarTower.algebraMap_apply M T W]
  letI : IsScalarTower C T W := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply C M W,IsScalarTower.algebraMap_apply C M T,
      IsScalarTower.algebraMap_apply M T W]
  let R := inside W B
  have hR : FiniteDimensional E R := Module.Finite.of_surjective
    (B.equivMap (IsScalarTower.toAlgHom E T W)).toLinearMap
    (B.equivMap (IsScalarTower.toAlgHom E T W)).surjective
  refine ⟨R,hR,inside_meet (Ω := W) hi,algebraMap T W z,fun h => hz (inside_mem.mp h),
    hz'.algHom (IsScalarTower.toAlgHom C T W),?_⟩
  intro U hu
  exact inside_generate hg U (fun a h => U.algebraMap_mem (⟨a,h⟩ : R)) hu z

set_option maxHeartbeats 850000 in
omit [CharZero Ω] in
theorem finite_curve (ρ : A7 ≃* (L ≃ₐ[K] L)) (hf : K.FG) (ht : Algebra.trdeg k K = 3) :
    ∃ R : IntermediateField K Ω, FiniteDimensional K R ∧
      R.restrictScalars k ⊓ L.restrictScalars k = K ∧
      ∃ (C : IntermediateField k K) (h : K) (z : Ω),
        Algebra.trdeg k C = 1 ∧ Transcendental C h ∧
        z ∈ stageField L (R.restrictScalars k) ∧ z ∉ R ∧ IsAlgebraic C z := by
  obtain ⟨C,hd,hc,ha,h,hh⟩ := auxiliary_curve K (top_fg hf) ht
  by_cases hn : NewAlgebraic C K L
  · obtain ⟨z,hz,hz'⟩ := hn
    refine ⟨⊥,inferInstance,?_,C,h,z,hd,hh,?_,?_,hz'.algHom (IsScalarTower.toAlgHom C L Ω)⟩
    · exact le_antisymm (fun a h => (mem_bot.mp h.1).elim fun b e =>
        (show (b : Ω) = a from e) ▸ b.property) (le_inf (base_le _) (base_le _))
    · exact subset_adjoin _ _ z.property
    · intro he
      obtain ⟨a,ha⟩ := mem_bot.mp he
      exact hz (mem_bot.mpr ⟨a,Subtype.ext ha⟩)
  obtain ⟨R,hR,hi,z,hz,hz',hg⟩ :=
    diagonal_inside (W := Ω) ρ (relative_trivial hc hn) ha
  refine ⟨R,hR,le_antisymm ?_ (le_inf (base_le R) (base_le L)),
    C,h,z,hd,hh,?_,hz,hz'⟩
  · intro a hu
    obtain ⟨b,hb⟩ := hi (⟨a,hu.2⟩ : L) hu.1
    exact (show (b : Ω) = a from congrArg Subtype.val hb) ▸ b.property
  · exact hg (stageField L (R.restrictScalars k)) (fun a => subset_adjoin _ _ a.property)

set_option maxHeartbeats 650000 in
/-- Расширение R конечно над K, линейно несвязано с L.
Во всех трёх примерах используется одно действие на LR/R. -/
theorem realize (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : PermutesSeven ρ x) (hi : Function.Injective x)
    (hf : K.FG) (ht : Algebra.trdeg k K = 3) :
    ∃ R : IntermediateField K Ω, FiniteDimensional K R ∧
      R.restrictScalars k ⊓ L.restrictScalars k = K ∧
      ∃ π : A7 ≃* (stageField L (R.restrictScalars k) ≃ₐ[R.restrictScalars k]
        stageField L (R.restrictScalars k)),
        PermutesSeven π (fun i => stageValue L (R.restrictScalars k) (x i)) ∧
        Algebra.trdeg k (stageField L (R.restrictScalars k)) = 3 ∧
        Rows k π 1 ∧ Rows k π 2 ∧ Rows k π 3 := by
  obtain ⟨R,hR,hm,C,h,z,hd,hh,hz,ho,ha⟩ := finite_curve ρ hf ht
  let E := R.restrictScalars k
  let M := stageField L E
  have hl : K ≤ E := base_le R
  letI : IsGalois E M := stage_galois L hl
  obtain ⟨π,hπ⟩ := stage_action ρ x hρ hl hm
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E M
  have he : Algebra.trdeg k E = 3 := finite_trdeg (M := R) ht
  have hc : Algebra.trdeg k M = 3 := finite_trdeg (M := M) he
  have hj : Function.Injective (fun i => stageValue L E (x i)) :=
    fun _ _ e => hi (Subtype.ext (congrArg (fun z : stageField L E => (z : Ω)) e))
  obtain ⟨D,hD,hs,hg,_⟩ := external_inside M π hl C hd hh hz ho ha
  exact ⟨R,hR,hm,π,hπ,hc,all_rows π (x := fun i => stageValue L E (x i)) hπ hj hD hc hs hg⟩

set_option maxHeartbeats 650000 in
/-- Три строки с точными числами выборов знаков на общем поле.
Каждое значение z получается одним многочленом от семи исходных корней. -/
theorem sharpness (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : PermutesSeven ρ x) (hi : Function.Injective x)
    (hf : K.FG) (ht : Algebra.trdeg k K = 3) :
    ∃ R : IntermediateField K Ω, FiniteDimensional K R ∧
      R.restrictScalars k ⊓ L.restrictScalars k = K ∧
      ∃ π : A7 ≃* (stageField L (R.restrictScalars k) ≃ₐ[R.restrictScalars k]
        stageField L (R.restrictScalars k)),
        let y := fun i => stageValue L (R.restrictScalars k) (x i)
        PermutesSeven π y ∧
        Witness k π y 0 0 64 ∧ Witness k π y 0 1 63 ∧ Witness k π y 1 7 56 := by
  obtain ⟨R,hR,hm,π,hπ,hc,hr⟩ := realize ρ x hρ hi hf ht
  let E := R.restrictScalars k
  letI : IsGalois E (stageField L E) := stage_galois L (base_le R)
  have hj : Function.Injective (fun i => stageValue L E (x i)) :=
    fun _ _ e => hi (Subtype.ext (congrArg (fun z : stageField L E => (z : Ω)) e))
  exact ⟨R,hR,hm,π,hπ,table hπ hj hc hr⟩

end Septic.SignFraction
