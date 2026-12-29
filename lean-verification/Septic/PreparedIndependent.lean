import Septic.PreparedPermutation
import Septic.PairDifferences
import Septic.ShortMultiples

/-! Записка 49, §6. От двух проекций к независимости семи точек
по модулю постоянных на слое. Проверены и перенос соотношений,
и все ненулевые целые множители. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist
open scoped Classical IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k] [CharZero M]
    [IsAlgClosed M] {K E D : IntermediateField k M} {L : IntermediateField K M}
    [IsGalois K L] [IsGalois E M] {x t : Label → M} {U W : Form M} {z : Row M}
    {a b c : M}

set_option maxHeartbeats 800000 in
theorem Prepared.independent_of_shifts (h : Prepared D x t U W z)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (hm : Algebra.trdeg k M = 3) (hs : SimpleHessian t)
    (ht : ((∀ m, t m ∈ D) ∧ crossRank k t ≠ 0) ∨ crossRank k t = 3)
    (hc : ConjugatePairs E x t)
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L) (hρ : PermutesSeven ρ y)
    (hy : L.val ∘ y = x) (s : FullStage L E)
    (i l n : Fin 3) (hil : i ≠ l) (hn : n = i ∨ n = l)
    [(model (familyJ U W z n)).IsElliptic]
    (C : VariableChange M) (hC : C • pointed (centered U W z n) = model (familyJ U W z n)) :
    letI := h.regular.centered_elliptic n
    let P := fun m => changeEquiv hC (h.regular.points hx n m)
    Cubic.Shifted P x → Cubic.Shifted P t →
      Cubic.Independent (pairBase k (familyJ U W z i) (familyJ U W z l)) P := by
  letI := h.regular.centered_elliptic n
  intro P hP hT
  let F := pairBase k (familyJ U W z i) (familyJ U W z l)
  have hp := h.permuted hx hc ρ y hρ hy s i l n C hC
  have hd := h.difference hi hx hm hs ht i l n hil hn P hP hT
  obtain ⟨_,_,_,hsum⟩ := h.all_sums hi hx hc ρ y hρ hy s i l n hil hn
  obtain ⟨_,hF,hf,_⟩ := h.fiber_movement hm (septic_crossRank hi hx hm) i l hil
  let j := familyJ U W z n
  have hj : j ∈ F := by
    let A := k⟮familyJ U W z i,familyJ U W z l⟯
    have hh : j ∈ A := subset_adjoin k _ (by rcases hn with rfl | rfl <;> simp [j])
    exact (algebraicClosure A M).algebraMap_mem (⟨j,hh⟩ : A)
  have hu : IsAlgebraic F (j/(1728-j)) := by
    have he := F.div_mem hj (F.sub_mem (show (1728:M) ∈ F by norm_num) hj)
    exact isAlgebraic_algebraMap (⟨_,he⟩ : F)
  have hv : (model (⟨j,hj⟩ : F)).baseChange M = model j := base_model _
  letI : (short (j/(1728-j))).IsElliptic :=
    (inferInstance : (model (familyJ U W z n)).IsElliptic)
  exact Cubic.independence hF hf hv
    (fun _ hR _ hN => multiples_over hF hf hv hu hR hN) hp (hsum C hC) hd

end Septic.Diagram
