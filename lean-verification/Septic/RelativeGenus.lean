import Septic.RelativeBound
import Septic.GenusForms

/-! Записка 49, §7. К роду постоянной кривой после расширения констант
прибавляется четырнадцать. -/
namespace Septic.ConstantCurve
open IntermediateField WeierstrassCurve Affine Deformation Density InvariantForm Twist Cubic
open scoped Classical IntermediateField

theorem count_contribution {F L : Type} [Field F] [Field L] [Algebra F L]
    [CharZero L] [IsAlgClosed F] (h : CurveField F L) (g : ℕ)
    (hc : ∀ (d : Derivation F L L) (z : L), Transcendental F z → d z = 1 →
      ∀ (n : ℕ) (c : Fin n → L), (∀ j, RegularForm d (c j)) → LinearIndependent F c →
        14 + n ≤ g) : 14 + gapGenus F L ≤ g := by
  obtain ⟨d,z,hz,he,b,hr,hi⟩ := h.normalized_forms
  exact hc d z hz he _ b hr hi

variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M]
    {p q : M} {D : IntermediateField k M} [CharZero k] [IsAlgClosed k] [IsAlgClosed M]

set_option synthInstance.maxHeartbeats 150000 in
theorem relative_genus (hi : AlgebraicIndependent k ![p,q])
    (hi' : AlgebraicIndependent D ![p,q]) (hm : Algebra.trdeg k M = 3)
    (hd : Algebra.trdeg k D = 1) (hD : D.FG) :
    let F := pairBase k p q
    let L := adjoin F (D : Set M)
    ∀ (a b : F), (a:M) = p → (b:M) = q → a ≠ 0 → a ≠ 1728 → b ≠ 0 → b ≠ 1728 →
    ∀ (P : Label → Points (model a) M) (Q : Label → Points (model b) M),
      Generates (fourteen P Q) →
    ∀ K : IntermediateField F M, K.FG → pointField (fourteen P Q) ≤ K → L ≤ K →
      CurveField F K ∧ CurveField F L ∧ L < K ∧
      14 + gapGenus F L ≤ gapGenus F K := by
  intro F L a b ha hb ha₀ ha₁ hb₀ hb₁ P Q hg K hfg hdK hl
  letI : IsAlgClosed F := (algebraicClosure.isAlgClosure k⟮p,q⟯ M).isAlgClosed
  obtain ⟨hK,hL,hne,ht⟩ := contribution hi hi' hm hd hD a b ha hb ha₀ ha₁ hb₀ hb₁
    P Q hg K hfg hdK hl
  exact ⟨hK,hL,hne,count_contribution hL _ ht⟩

end Septic.ConstantCurve
