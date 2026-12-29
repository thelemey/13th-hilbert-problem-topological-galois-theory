import Septic.NinetySpeed
import Septic.NinetyOneRoot
import Septic.SepticSpeeds

/-! Записка 52. Семь точек для гладкой диаграммы выбираются одним многочленом от заданных корней. -/
namespace Septic.Ninety
open IntermediateField Module Descent Diagram
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x w t : Label → Ω} {a b c l₀ p q r : Ω} {l : k}

def Selected (k : Type) [Field k] [Algebra k Ω] (x t : Label → Ω) : Prop :=
  ∃ (U V : Form Ω) (z : Row Ω) (p q u v : Ω), RegularPencil x t U V z ∧
    StrongArrows k x t (Diagram.member U V (z 0)) p q ∧
    CriticalPairData (chart (transpose (Diagram.member U V (z 0)))) u v ∧ u ≠ v

set_option maxHeartbeats 600000 in
theorem select_diagram {T : IntermediateField E Ω} [IsGalois E T]
    (π : A7 ≃* (T ≃ₐ[E] T)) {X : Label → T} (hp : PermutesSeven π X)
    (hx : RootLabels a b c (T.val ∘ X)) (hi : AlgebraicIndependent k ![a,b,c])
    (ht : Algebra.trdeg k Ω = 3) (he : Algebra.trdeg k E = 3) (hk : coeffField k a b c ≤ E)
    (ha : PairedAction E (T.val ∘ X) w) (hw : labelField k w ≤ T.restrictScalars k)
    (hin : Function.Injective w) (hd : Algebra.trdeg k (labelField k w) = 1) :
    ∃ (P : Polynomial k) (t : Label → T), P.natDegree ≤ 13 ∧ T.val ∘ t = polynomialLabels P w ∧
      PermutesSeven π t ∧ Function.Injective t ∧ crossRank k (T.val ∘ t) = 1 ∧
      Selected k (T.val ∘ X) (T.val ∘ t) := by
  letI := Finite.of_equiv A7 π.toEquiv
  letI := IsGalois.finiteDimensional_of_finite E T
  have hm : Algebra.trdeg k T = 3 := trdeg_algebraic_three he
  letI : IsScalarTower k T Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := algebraic_after_three hm ht
  let j := IsScalarTower.toAlgHom k T Ω
  have hh (i) : ![a,b,c] i ∈ Set.range (algebraMap T Ω) :=
    ⟨algebraMap E T ⟨_,hk (subset_adjoin k _ (Set.mem_range_self i))⟩,rfl⟩
  obtain ⟨_,_,_,ha',hb⟩ := recover_labels (y := X) hi hx hh
  obtain ⟨W,hW,hπ⟩ := paired_labels π hp (fun _ => rfl) hx.inj ha hw
  let D := labelField k W
  have hd' : Algebra.trdeg k (D.map j) = 1 := by
    have hu : j ∘ W = w := funext hW
    unfold D labelField
    rw [adjoin_map,← Set.range_comp,hu]
    exact hd
  have hD := (D.equivMap j).trdeg_eq.trans hd'
  have hj : Function.Injective W := fun i b h => hin
    ((hW i).symm.trans ((congrArg T.val h).trans (hW b)))
  obtain ⟨P,t,hP,ht',⟨htπ,hti,htm,htr,U,V,z,hz⟩,δ,hδ⟩ :=
    prescribed_speeds Ω hπ hj (fun i => subset_adjoin k _ (Set.mem_range_self i)) ha' hb hm hD
  have H : Prepared (D.map j) (T.val ∘ X) (j ∘ t) U V z := hz
  obtain ⟨p,q,hpq⟩ := Prepared.strong H hd' ht (fun i => ⟨_,htm i,rfl⟩) (j.injective.comp hti)
    (ambient_realizes j (realizes_constants π htπ)) δ hδ 0
  obtain ⟨u,v,hc,_,huv⟩ := independent_critical (H.relative.r 0)
  refine ⟨P,t,hP,?_,htπ,hti,(crossRank_map j t).trans htr,U,V,z,p,q,u,v,H.regular,
    hpq,hc,sub_ne_zero.mp (moving_distinct huv)⟩
  rw [ht']
  funext i
  change j (Polynomial.aeval (W i) P) = Polynomial.aeval (w i) P
  rw [← Polynomial.aeval_algHom_apply,show j (W i) = w i from hW i]

end Septic.Ninety
