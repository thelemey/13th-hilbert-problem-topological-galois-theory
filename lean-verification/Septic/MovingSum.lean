import Septic.PencilSum

/-! Записка 49, §§6–7. Сумма семи точек равна 4Qₓ в исходной
модели. Абсцисса этой суммы на любой короткой модели трансцендентна
над полем констант слоя. -/
namespace Septic.Diagram
open WeierstrassCurve Affine IntermediateField Pointed Twist Quarter
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero M] [IsAlgClosed M]
    {a b c : M} {x t : Label → M} {U W : Form M} {z : Row M}
    {D B : IntermediateField k M}

set_option maxHeartbeats 600000 in
theorem Prepared.moving_sum (h : Prepared D x t U W z)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (i l n : Fin 3) (hil : i ≠ l) (hn : n = i ∨ n = l)
    (hb : ∀ j, centered U W z n j ∈ B) (ho : ∀ m, x m - residualX U W ∉ B) :
    let F := pairBase k (familyJ U W z i) (familyJ U W z l)
    let Q := centered U W z n
    let V := model (familyJ U W z n)
    let P := h.regular.points hx n
    let R := h.regular.reflectionPoint hx n
    letI := h.regular.centered_elliptic n
    (∑ m, P m) = (4:ℕ) • R ∧
    ∃ _ : V.IsElliptic, (∃ C : VariableChange M, C • pointed Q = V) ∧
      ∀ (C : VariableChange M) (hc : C • pointed Q = V),
        ∃ u : M, axis (∑ m, changeEquiv hc (P m)) = some u ∧ Transcendental F u := by
  intro F Q V P R
  letI : (pointed Q).IsElliptic := h.regular.centered_elliptic n
  obtain ⟨C,hC,_⟩ := h.exists_four hx i l n hil hn
  letI : V.IsElliptic := by
    change (model (familyJ U W z n)).IsElliptic
    rw [← hC]
    exact inferInstance
  have hh (T : VariableChange M) (hT : T • pointed Q = V) :
      ∃ u : M, axis ((4:ℕ) • changeEquiv hT R) = some u ∧ Transcendental F u :=
    (moving_reflection hT (h.regular.origin_data hx n).1 (h.regular.origin_data hx n).2
      (h.four hx i l n hil hn T hT)).2
  have hr : (4:ℕ) • R ≠ 0 := by
    intro he
    obtain ⟨u,hu,_⟩ := hh C hC
    rw [← map_nsmul,he,map_zero] at hu
    exact Option.noConfusion (show (none : Option M) = some u from hu)
  have he : (∑ m, P m) = (4:ℕ) • R := h.regular.sum hi hx n hb ho hr
  refine ⟨he,by infer_instance,⟨C,hC⟩,fun T hT => ?_⟩
  rw [← map_sum,he,map_nsmul]
  exact hh T hT

def MovingSums (k : Type) [Field k] [Algebra k M] {x t : Label → M} {U W : Form M}
    {z : Row M} (h : RegularPencil x t U W z) {a b c : M} (hx : RootLabels a b c x) : Prop :=
  ∀ i l n : Fin 3, i ≠ l → (n = i ∨ n = l) →
    let F := pairBase k (familyJ U W z i) (familyJ U W z l)
    let Q := centered U W z n
    let V := model (familyJ U W z n)
    let P := h.points hx n
    letI := h.centered_elliptic n
    (∑ m, P m) = (4:ℕ) • h.reflectionPoint hx n ∧
    ∃ _ : V.IsElliptic, (∃ C : VariableChange M, C • pointed Q = V) ∧
      ∀ (C : VariableChange M) (hc : C • pointed Q = V),
        ∃ u : M, axis (∑ m, changeEquiv hc (P m)) = some u ∧ Transcendental F u

theorem Prepared.all_sums {E K : IntermediateField k M} {L : IntermediateField K M}
    [IsGalois K L] [IsGalois E M] (h : Prepared D x t U W z)
    (hi : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (hc : ConjugatePairs E x t) (ρ : A7 ≃* (L ≃ₐ[K] L)) (y : Label → L)
    (hρ : PermutesSeven ρ y) (hy : L.val ∘ y = x) (s : FullStage L E) :
    MovingSums k h.regular hx := by
  obtain ⟨hb,ho⟩ := h.regular.label_separation hc hx ρ y hρ hy s
  exact fun i l n hil hn => h.moving_sum hi hx i l n hil hn (hb n) ho

end Septic.Diagram
