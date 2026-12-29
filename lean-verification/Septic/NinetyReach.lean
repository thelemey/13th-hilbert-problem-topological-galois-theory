import Septic.NinetyFixStage
import Septic.NinetySurface
import Septic.NinetySevenOver
import Septic.NinetyGenus

/-! Записка 52. Допустимый шаг §7 при сжатии размерности не выше двух. Обе степени и вся группа сохраняются. -/
namespace Septic.Ninety
open IntermediateField Module Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x : Label → Ω} {z : Ω}

theorem positive_rank {B P : Type} [Field B] [Field P] [Algebra B P]
    (hf : FiniteDimensional B P) : 0 < finrank B P := finrank_pos

theorem tower_degree (h : Tower K E) : 0 < extensionDegree K E := by
  induction h with
  | refl =>
    rw [degree_eq le_rfl]
    have h : extendScalars (le_rfl : K ≤ K) = ⊥ := by
      exact eq_bot_iff.mpr (fun x hx => mem_bot.mpr ⟨⟨x,hx⟩,rfl⟩)
    rw [h,IntermediateField.finrank_bot]
    decide
  | snoc t s ih =>
    rw [← degree_mul t.le s.le,degree_eq s.le]
    exact Nat.mul_pos ih (positive_rank s.finite)

def Reached (L : IntermediateField K Ω) (E : IntermediateField k Ω) (x : Label → Ω) (l : k) : Prop :=
  ∃ (F : IntermediateField k Ω) (w : Label → Ω) (t : labelField k w),
    Septic.Step E F ∧ FullStage L F ∧ extensionDegree E F = 90 ∧
    extensionDegree (E ⊔ L.restrictScalars k) (F ⊔ L.restrictScalars k) = 90 ∧
    Compression L F (labelField k w) ∧ PairedAction F x w ∧
    Model l t (labelIn k w) ∧ gapGenus k (labelField k w) = 136

variable [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω] [IsGalois K L]

theorem reach [Algebra ℚ k] (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    {l : k} (hlam : Parameter l) (ρ : A7 ≃* (L ≃ₐ[K] L)) (X : Label → L) (hp : PermutesSeven ρ X)
    (hX : ∀ i, (X i).val = x i) (hi : Function.Injective x)
    (hf : K.FG) (ht : Algebra.trdeg k K = 3)
    (s : FullStage L E) (hd : Drops k E (stageField L E) Ω) : Reached L E x l := by
  letI := stage_galois L s.tower.le
  obtain ⟨π,hπ⟩ := stage_action ρ X hp s.tower.le s.inter
  have hm := (drops_iff_compression π Ω).mp hd
  obtain ⟨B,hb,z,w,t,hz,hdeg,m,hw,ha⟩ := surface (Ω:=Ω) π hk hlam
    (top_fg (s.tower.fg hf)) (s.tower.trdeg.trans ht) hm
  let F := E⟮z⟯.restrictScalars k
  have hs : Septic.Step E F := step_iff_adjoin.mpr ⟨B,by rw [hb]; norm_num,z,hz,rfl⟩
  have hs' : FullStage L F := by
    refine primitive_full s π hs (fun g => ?_)
    obtain ⟨σ,hσ,hτ,_⟩ := ha g
    exact ⟨σ,hσ,hτ⟩
  have he : extensionDegree E F = 90 := (degree_restrict E⟮z⟯).trans hdeg
  have hd' := degree_cancel (le_sup_left (b:=L.restrictScalars k))
    (sup_le_sup_right hs.le _) hs.le le_sup_left (full_degree ρ s.tower.le s.inter)
      (full_degree ρ hs'.tower.le hs'.inter) Nat.card_pos
  have hp' : PairedAction F x w := by
    intro g
    obtain ⟨σ,hσ,hτ,hν⟩ := ha g
    have hh (a : F) : σ (algebraMap F Ω a) = algebraMap F Ω a := fixes_adjoin σ hσ a
    refine ⟨AlgEquiv.ofRingEquiv (f:=σ.toRingEquiv) hh,fun i => ?_,hν⟩
    have he' := hτ (stageValue L E (X i))
    rw [hπ] at he'
    exact (congrArg σ (hX i).symm).trans (he'.trans (hX _))
  have hl : labelField k w ≤ F ⊔ L.restrictScalars k := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact primitive_inside (L:=L) (mem_adjoin_simple_self E z) hs.le (hw i)
  have hw' : Function.Injective w := fun a b hh => m.inj (Subtype.ext hh)
  have hg := seven_labels ρ X hp hX hi hw' hp' hs'.tower.le hs'.inter hl
  exact ⟨F,w,t,hs,hs',he,hd'.symm.trans he,
    ⟨hs'.tower.le,tower_degree hs'.tower,hs'.inter,m.properties.1,hl,hg⟩,hp',m,m.genus⟩

end Septic.Ninety
