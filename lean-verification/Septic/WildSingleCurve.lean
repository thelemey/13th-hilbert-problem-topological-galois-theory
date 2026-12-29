import Septic.WildSingleField
import Septic.HasseResidueCover

/-! Записка 56. §5. Для кривой записки 55 достаточно присоединить поле разложения T⁷ + aT³ + aT² + a⁶T + 1. -/
namespace Septic.Wild
open Polynomial IntermediateField HasseWitt Descent
open scoped Classical IntermediateField
variable {K Ω M : Type} [Field K] [Field Ω] [Field M] [Algebra K Ω]
variable {a b c : Ω} {x : Label → Ω} [CharZero Ω] [IsAlgClosed Ω]

noncomputable def axisPoly (K : Type) [Field K] [Algebra K Ω] (a : Ω) : Polynomial K⟮a⟯ :=
  let t := parameter K a
  septic t t (t^6)

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem axis_mem (y : Ω) : y ∈ (axisPoly K a).rootSet Ω ↔ f a a (a^6) y = 0 := by
  have hn : axisPoly K a ≠ 0 := (monic_septic _ _ _).ne_zero
  rw [mem_rootSet_of_ne hn]
  unfold axisPoly
  dsimp only
  rw [Scan.eval_over,_root_.map_pow]
  rfl

def ExcludesCurve (E : IntermediateField K Ω) (a b c : Ω) (x : Label → Ω)
    (π : A7 ≃* (labelField E x ≃ₐ[E] labelField E x)) : Prop :=
  let L := labelField E x
  ∀ (V : ValuationSubring L) (k : Type) [Field k] [CharP k 17] [IsAlgClosed k]
    [Algebra k (Resid V)] (t : Resid V), Transcendental k t →
    ∀ A B C : E, A.val = a → B.val = b → C.val = c →
    Reduces V (algebraMap E L A) t → Reduces V (algebraMap E L B) t →
    Reduces V (algebraMap E L C) (t^6) → ∀ g, Preserves V (π g) → g = 1

omit [CharZero Ω] in
theorem exclude_curve (hx : RootLabels a b c x) {E : IntermediateField K Ω}
    (hs : ∀ y, f a a (a^6) y = 0 → y ∈ E)
    {π : A7 ≃* (labelField E x ≃ₐ[E] labelField E x)} (hπ : PermutesSeven π (labelIn E x)) :
    ExcludesCurve E a b c x π := by
  unfold ExcludesCurve
  intro L V k _ _ _ _ t ht A B C hA hB hC ha hb hc g hg
  have hh : RootLabels (algebraMap E Ω A) (algebraMap E Ω B) (algebraMap E Ω C) x :=
    by change RootLabels A.val B.val C.val x;rw [hA,hB,hC];exact hx
  refine trivial_stabilizer hh.lift_K ha hb hc (family_separable ht)
    (residual_split (Ω:=Ω) ha ha (ha.pow 6) ?_) (hπ g) hg
  intro y hy
  rw [_root_.map_pow] at hy
  change f A.val A.val (A.val^6) y = 0 at hy
  rw [hA] at hy
  exact ⟨⟨y,hs y hy⟩,rfl⟩

theorem single_curve (hi : AlgebraicIndependent K ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg K Ω = 3) :
    let F := K⟮a⟯
    let p := axisPoly K a
    let D := adjoin F (p.rootSet Ω)
    let B := orientedBase K a b c x
    let E := B ⊔ D.restrictScalars K
    let L := labelField E x
    IsSplittingField F D p ∧ FiniteDimensional F D ∧ 0 < extensionDegree B E ∧
    E ⊓ (septicField K a b c x).restrictScalars K = B ∧
    ∃ π : A7 ≃* (L ≃ₐ[E] L), PermutesSeven π (labelIn E x) ∧ ExcludesCurve E a b c x π := by
  intro F p D B E L
  obtain ⟨hs,hf,he,hj,π,hπ⟩ := axis_adjoin hi hx ht p
  refine ⟨hs,hf,he,hj,π,hπ,exclude_curve hx ?_ hπ⟩
  intro y hy
  exact (show D.restrictScalars K ≤ E from le_sup_right)
    (subset_adjoin F _ ((axis_mem (K:=K) y).mpr hy))

end Septic.Wild
