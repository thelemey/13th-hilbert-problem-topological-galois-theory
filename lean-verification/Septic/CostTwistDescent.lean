import Septic.CostTwistPoint
import Septic.CostTwistIdeal
import Septic.CostCompression

/-! Записка 60. §4. По точке свободного скрученного сечения алгебра уравнения спускается к d параметрам. -/
namespace Septic.Cost
open Torus Descent Finset IntermediateField
open scoped Classical IntermediateField
variable {M : Type} [Field M] {m n r : ℕ} {e : Fin m ⊕ Fin r ≃ Fin n}
    {x : Fin n → M} {B : Fin n × Fin (m+1) → M} {t : Fin (m+1) → M}
variable {k : Type} [Field k] [Algebra k M] {V : ValuationSubring M}
variable {d : ℕ} {E : IntermediateField k M}
variable [CharZero M] [IsAlgClosed M]

omit [CharZero M] [IsAlgClosed M] in
theorem permutes_coefficients (hi : Function.Injective x) (he : unorderedField k x ≤ E) :
    PermutesRoots E x := root_permutation hi he

theorem twist_descent (hi : Function.Injective x) (he : unorderedField k x ≤ E)
    (hb : ∀ u, B u ∈ unorderedField k x) (ht : PlaneSol (twisted x B) t)
    (hu : ∀ j, t j ∈ E) (hd : 0 < d)
    (hn : n = m + (d+1)) (hf : Function.Injective (plane (twisted x B) t))
    (hz : ∀ i, plane (twisted x B) t i ≠ 0) (hs : invSum (plane (twisted x B) t) ≠ 0) :
    Descends E x d := by
  apply compress_action he hi (normalized_injective hf hs) (normalized_trdeg k hd hn ht.2 hz hs)
  intro σ
  obtain ⟨g,hg⟩ := root_permutation hi he σ
  let f := σ.toRingEquiv.toRingHom
  have hh (u) : f (B u) = B u := σ.commutes (⟨_,he (hb u)⟩ : E)
  have heq : f ∘ t = t := funext fun j => σ.commutes (⟨_,hu j⟩ : E)
  refine ⟨g,hg,normalized_action f g ?_⟩
  intro i
  rw [twist_plane_action (σ:=f) hg hh,heq]

open scoped Nat in
theorem twisted_point_descent (hi : Function.Injective x)
    (hb : ∀ u, B u ∈ unorderedField k x) (hd : 0 < d) (hm : 0 < m)
    (hn : n = m + (d+1)) (h : StandardPlaces (d+1) (twisted x B)) :
    ∃ (t : Fin (m+1) → M) (E : IntermediateField k M), PlaneSol (twisted x B) t ∧
      E = (adjoin (unorderedField k x) (Set.range t)).restrictScalars k ∧
      0 < extensionDegree (unorderedField k x) E ∧
      extensionDegree (unorderedField k x) E ≤ m ! ∧ Descends E x d := by
  let e : Fin m ⊕ Fin (d+1) ≃ Fin n := finSumFinEquiv.trans (finCongr hn.symm)
  obtain ⟨t,E,ht,hE,he,hu,hp,hb'⟩ := (permutes_coefficients (E:=unorderedField k x) hi le_rfl).point hb e
    (by omega) h
  obtain ⟨hf,hz,hs⟩ := h.free ht e hm (by omega)
  exact ⟨t,E,ht,hE,hp,hb',twist_descent hi he hb ht hu hd hn hf hz hs⟩

end Septic.Cost
