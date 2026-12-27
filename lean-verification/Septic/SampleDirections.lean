import Septic.SepticTangent
import Septic.DifferentialCriterion

/-! Записка 47. Семь корней и семь свободных правых координат
в одном кольце нормирования вместе с первыми производными. -/
namespace Septic.Diagram.Sample
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M}

structure Directions (d : Fin 3 → Derivation k M M) (a b c : M) (T : Label → M) : Prop where
  normalized : ∀ i l : Fin 3, d i (![a,b,c] l) = if l = i then 1 else 0
  stationary : ∀ i l, d i (T l) = 0

theorem sample_directions [CharZero M] (h : AlgebraicIndependent k (Sum.elim T ![a,b,c])) :
    ∃ d : Fin 3 → Derivation k M M, Directions d a b c T := by
  classical
  let y := Sum.elim T ![a,b,c]
  obtain ⟨S,hs,hb⟩ := exists_isTranscendenceBasis_superset h.to_subtype_range
  have hh (i : Fin 3) : ∃ δ : Derivation k M M, ∀ n : Label ⊕ Fin 3,
      δ (y n) = if n = .inr i then 1 else 0 := by
    obtain ⟨δ,hδ⟩ := derive_basis hb (fun z => if (z : M) = y (.inr i) then 1 else 0)
    refine ⟨δ,fun n => ?_⟩
    have hu : Function.Injective y := h.injective
    simpa only [hu.eq_iff,apply_ite (algebraMap k M),map_one,map_zero] using
      hδ ⟨y n,hs (Set.mem_range_self n)⟩
  choose d hd using hh
  refine ⟨d,fun i l => ?_,fun i l => ?_⟩
  · simpa only [Sum.inr.injEq] using hd i (.inr l)
  · exact (hd i (.inl l)).trans (if_neg (by simp))

theorem scalar_directions : ∀ i,
    (7*(roots i)^6 + 3*jet 1 1 0 0*(roots i)^2 + 2*jet 1 0 1 0*(roots i) + jet 169 0 0 1).fst ≠ 0 :=
  by decide +kernel

theorem AtSample.root_jets (h : AtSample V j a b c x T) (hd : Directions d a b c T)
    (hx : RootLabels a b c x) (i : Label) : JetMatch V j d (x i) (roots i) := by
  have ha : JetMatch V j d a (jet 1 1 0 0) := by
    refine JetMatch.build h.first (fun i => ?_)
    rw [show d i a = _ from hd.normalized i 0]
    fin_cases i <;> simp [jet] <;> first | exact Reduces.one _ | exact Reduces.zero _
  have hb : JetMatch V j d b (jet 1 0 1 0) := by
    refine JetMatch.build h.second (fun i => ?_)
    rw [show d i b = _ from hd.normalized i 1]
    fin_cases i <;> simp [jet] <;> first | exact Reduces.one _ | exact Reduces.zero _
  have hc : JetMatch V j d c (jet 169 0 0 1) := by
    refine JetMatch.build h.third (fun i => ?_)
    rw [show d i c = _ from hd.normalized i 2]
    fin_cases i <;> simp [jet] <;> first | exact Reduces.one _ | exact Reduces.zero _
  exact match_septic ha hb hc (hx.roots i) (septic_roots i) (scalar_directions i) (h.labels i)

theorem AtSample.target_jets (h : AtSample V j a b c x T) (hd : Directions d a b c T)
    (i : Label) : JetMatch V j d (T i) (t i) := by
  refine JetMatch.build (h.right i) (fun l => ?_)
  rw [hd.stationary,show (t i).snd l = 0 from rfl,map_zero]
  exact Reduces.zero V

end Septic.Diagram.Sample
