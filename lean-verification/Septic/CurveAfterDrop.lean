import Septic.CurveTransition
import Septic.FixedShift

/-! Записка 41, лемма 3. Из сжатия на данном этапе строим
поле кривой с точным действием и независимым h. -/
namespace Septic
open IntermediateField

variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K E : IntermediateField k Ω} {L : IntermediateField K Ω}
    [IsGalois K L]

theorem external_stage (s : FullStage L E)
    (π : A7 ≃* (stageField L E ≃ₐ[E] stageField L E))
    (hf : E.FG) (he : Algebra.trdeg k E = 3)
    (hm : HasCompression k π) {h : E} (hh : Transcendental k h) :
    ∃ (F : IntermediateField k Ω) (le : E ≤ F), (F = E ∨ Step E F) ∧ FullStage L F ∧
      ∀ τ : A7 ≃* (stageField L F ≃ₐ[F] stageField L F), ExternalCurve k τ (inclusion le h) := by
  letI := stage_galois L s.tower.le
  obtain ⟨B,hb,hr,hn⟩ := (compression_iff_surface π he).mp hm
  obtain ⟨C,hl,hd,hc,ht,ha⟩ := Curve.select_curve (top_fg hf) B hb hr hh
  obtain ⟨F,hs,hs',x,hx,hx',hx''⟩ := Curve.reach s π hl hb hr hn hc ha
  have le : E ≤ F := hs.elim (fun h => h.symm.le) Step.le
  letI := stage_galois L hs'.tower.le
  exact ⟨F,le,hs,hs',fun τ =>
    Curve.external_inside _ τ le C hd ht hx hx' hx''⟩

theorem curve_after_drop (ρ : A7 ≃* (L ≃ₐ[K] L)) (x : Label → L)
    (hρ : PermutesSeven ρ x) (hf : K.FG) (ht : Algebra.trdeg k K = 3)
    {h : K} (hh : Transcendental k h) : CurveAfterDrop L x h := by
  intro E t hi hd
  letI := stage_galois L t.le
  obtain ⟨π,hπ⟩ := stage_action ρ x hρ t.le hi
  have he : Transcendental k (inclusion t.le h) := by
    intro ha
    exact hh (mem_algebraicClosure_iff.mp
      ((map_mem_algebraicClosure_iff (inclusion t.le)).mp (mem_algebraicClosure_iff.mpr ha)))
  obtain ⟨F,le,_,s,hc⟩ := external_stage ⟨t,hi⟩ π (t.fg hf) (t.trdeg.trans ht)
    ((drops_iff_compression π Ω).mp hd) he
  obtain ⟨τ,hτ⟩ := stage_action ρ x hρ s.tower.le s.inter
  exact ⟨F,s.tower,s.inter,τ,hτ,hc τ⟩

end Septic
