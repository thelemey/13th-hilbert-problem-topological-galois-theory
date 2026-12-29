import Septic.SecantCollapse
import Septic.RationalMatches
import Septic.SharedCross
import Septic.AlgebraicTarget
import Septic.TwoSourceFields

/-! Записка 50. Лемма 3. Единственность источника ранга один с точностью до проективной замены. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField

variable [CharZero k] [CharZero M] [IsAlgClosed M]

theorem unique_source
    (ht : Function.Injective t) (hu : Function.Injective u) (hz : Function.Injective z)
    (hl : QuadMap t z) (hr : QuadMap u z)
    (rt : crossRank k t = 1) (ru : crossRank k u = 1) (rz : 3 ≤ crossRank k z)
    (h : FreeCross k t) : ProjectivePair t u := by
  let D := crossField k t
  let E := crossField k u
  obtain ⟨t',_,h₁⟩ := finite_frame k ht
  obtain ⟨u',_,h₂⟩ := finite_frame k hu
  let T := algebraMap D M ∘ t'
  let U := algebraMap E M ∘ u'
  have htD (i) : T i ∈ D := (t' i).property
  have huE (i) : U i ∈ E := (u' i).property
  have hi : Function.Injective T := h₁.injective ht
  have hj : Function.Injective U := h₂.injective hu
  have hL : QuadMap T z := hl.pre h₁.symm
  have hR : QuadMap U z := hr.pre h₂.symm
  obtain ⟨B,hD,hE,hb⟩ := two_sources D E rt ru
  obtain ⟨f,hf⟩ := six_of_rank hi hj hz hL hR (fun i => hD (htD i)) (fun i => hE (huE i)) hb rz
  obtain ⟨p,hp,hp',hp''⟩ := common_cross (h.projective h₁) htD huE (f := f)
    (le_trans (by decide : 4 ≤ 6) hf)
  obtain ⟨C,hD',hE',hc⟩ := shared_parameter rt ru hp hp' hp''
  have htC (i) := hD' (htD i)
  have huC (i) := hE' (huE i)
  obtain ⟨g,he,hg⟩ := rational_matches hi hj htC huC (f := f) (by omega)
  rw [he] at hf
  have hu' := matched_all hi hz hL hR htC huC hc.le rz (f := g) (by omega) hg
  exact h₁.trans (hu'.trans h₂.symm)

end Septic.Descent
