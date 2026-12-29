import Septic.FrameChain
import Septic.TraceFrame

/-! Записка 50. Из следового равенства при указанной матрице B сразу к обеим формулам и нормальному случаю. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

variable {L : IntermediateField K M} {T : IntermediateField E M}

structure FieldDescent (L : IntermediateField K M) (E D F₁ F₀ : IntermediateField k M) : Prop where
  le : F₀ ≤ E
  chain : FieldChain L D F₁ F₀
  group : SevenOver F₁ D
  normal : (¬ L ≤ normalClosure K (extendScalars (chain.base.trans chain.last)) M) →
    F₁ ⊓ (L.restrictScalars k ⊔ D) = K ⊔ (F₁ ⊓ D)

variable [CharZero k] [CharZero M] [IsAlgClosed k] [IsAlgClosed M] [Algebra.IsAlgebraic K M]
    [IsGalois K L] [IsGalois E T]

set_option maxHeartbeats 850000 in
theorem trace_descent (ρ : A7 ≃* (L ≃ₐ[K] L)) (U : Label → L) (hρ : PermutesSeven ρ U)
    (π : A7 ≃* (T ≃ₐ[E] T)) {X : Label → T} (hp : PermutesSeven π X)
    (hX : ∀ i, (U i).val = (X i).val)
    (hx : RootLabels a b c (T.val ∘ X)) (h₃ : crossRank k (T.val ∘ X) = 3)
    (hk : coeffField k a b c ≤ K) (hle : K ≤ E) (hm : E ⊓ L.restrictScalars k = K)
    (ht : Algebra.trdeg k E = 3) {i : Label} (σ : Label ↪ (E⟮X i⟯ →ₐ[E] T))
    (he : slots σ (rootAt E (X i)) = X) {z h : E⟮X i⟯} (hz : z ≠ 0)
    (hj : Function.Injective (slots σ z)) (hr : crossRank k (slots σ z) = 3)
    (hh : h ∈ elementU k E z) (hn : h ≠ 0)
    (hI : 7*(h^2/z)-algebraMap E E⟮X i⟯ (Algebra.trace E E⟮X i⟯ (h^2/z)) = 0)
    {H : Frame E} {δ : E} {Y : Label → T} (ho : H.On X Y) (hd : δ ≠ 1)
    (hy : ∀ j, (1-algebraMap E T δ*squared Y j)*slots σ z j = 1-squared Y j) :
    let B := ambientFrame H
    let D := crossField k (T.val ∘ slots σ h)
    let F₁ := coordinates K (branchQuad B)
    let F₀ := enlarge (coordinates K (entries B)) δ.val
    Algebra.trdeg k D = 1 ∧ Ruled D (crossField k (T.val ∘ slots σ z)) ∧
      FieldDescent L E D F₁ F₀ := by
  have hi : Function.Injective X := fun _ _ e => hx.inj (congrArg T.val e)
  have hd' : algebraMap E T δ ≠ 1 := by
    rw [← map_one (algebraMap E T)]
    exact (algebraMap E T).injective.ne hd
  obtain ⟨r,hc,hu,hv⟩ := trace_right π hp hi ht σ he hz hj hr hh hn hI hd' hy
  obtain ⟨hl,hf,hg⟩ := frame_chain ρ U hρ π hp (slots_permute π hp σ he h) hX hx h₃ hk
    hle hm ho hc hu hv
  let j := T.val.restrictScalars k
  have ht' := (crossRank_map j _).trans hc.rank
  obtain ⟨p,hp'⟩ := (seven_trace_iff (degree_seven π hp hi i) (h^2/z)).mpr hI
  have hq : p ≠ 0 := by
    intro he'
    apply div_ne_zero (pow_ne_zero 2 hn) hz
    rw [← hp',he',map_zero]
  have hs := (map_ne_zero_iff _ (algebraMap E M).injective).mpr hq
  have he' (l) : (j (slots σ h l))^2 = algebraMap E M p * j (slots σ z l) := by
    have hu' : slots σ h l ^ 2 = algebraMap E T p * slots σ z l := by
      rw [slots,slots,← map_pow,← (σ l).commutes,← map_mul,hp',div_mul_cancel₀ _ hz]
    rw [← map_pow,hu',map_mul]
    rfl
  obtain ⟨ha,hb⟩ := scale_square hs (j.injective.comp hj) he'
  exact ⟨ht',ruled_target ha (j.injective.comp hj) hb ht'
    (hr.ge.trans_eq (crossRank_map j _).symm) (cross_transfer j hc.free),
    hl,hf,hg,hf.normal ρ hg⟩

end Septic.Descent
