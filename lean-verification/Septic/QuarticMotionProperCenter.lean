import Septic.QuarticMotionStalkEvaluation
import Septic.QuarticMotionStalkDimension

/-! Записка 62. §7. Собственная модель и запрет регулярности в центре нормирования. -/
namespace Septic.QuarticMotion
open AlgebraicGeometry CategoryTheory
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {V : ValuationSubring M}
    {Z : Scheme.{0}} {π : Z ⟶ Spec (.of k)}
open IsLocalRing
variable {b : k →+* V} {g : Spec (.of V) ⟶ Z}

variable {I D : Type} {s : I → M} {x : D → M}

theorem over_base_lift {r : k →+* Resid V} (hr : OverBase V r) :
    ∃ b : k →+* V, ∀ a, (b a : M) = algebraMap k M a := by
  have hm (a : k) : algebraMap k M a ∈ V := by
    obtain ⟨v,hv,_⟩ := hr a
    rw [← hv]
    exact v.property
  exact ⟨(algebraMap k M).codRestrict V.toSubring hm,fun _ => rfl⟩

variable [IsIntegral Z]

theorem center_bound (hd : functionRank π ≤ 2)
    (h : ∀ F : IntermediateField k M, Algebra.trdeg k F ≤ 2 →
      ¬ ∀ l, RegularMix V F s (x l))
    (hb : ∀ a, (b a : M) = algebraMap k M a)
    (hg : g ≫ π = Spec.map (CommRingCat.ofHom b)) :
    ¬ ∀ l, RegularAtCenter hb hg s (x l) := by
  letI := stalkScalars π (g.base (closedPoint V))
  exact no_pair_regular (η:=stalkEvaluation hb hg) h (stalk_integral hb hg)
    ((stalk_rank π _).trans hd)

theorem proper_center [IsProper π] (hd : functionRank π ≤ 2)
    {r : k →+* Resid V} (hr : OverBase V r)
    (h : ∀ F : IntermediateField k M, Algebra.trdeg k F ≤ 2 →
      ¬ ∀ l, RegularMix V F s (x l))
    (η : Spec (.of M) ⟶ Z)
    (hη : η ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k M))) :
    ∃ (b : k →+* V) (hb : ∀ a, (b a : M) = algebraMap k M a)
      (g : Spec (.of V) ⟶ Z) (hg : g ≫ π = Spec.map (CommRingCat.ofHom b)),
      Spec.map (CommRingCat.ofHom (algebraMap V M)) ≫ g = η ∧
        ¬ ∀ l, RegularAtCenter hb hg s (x l) := by
  obtain ⟨b,hb⟩ := over_base_lift hr
  obtain ⟨g,he,hg⟩ := proper_lift η b hb hη
  exact ⟨b,hb,g,hg,he,center_bound hd h hb hg⟩

end Septic.QuarticMotion
