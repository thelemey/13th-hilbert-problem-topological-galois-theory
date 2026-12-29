import Septic.FrameEight
import Septic.CubicCritical
import Septic.StableCompositum
import Septic.MiddleIndex
import Septic.FixedCross

/-! Записка 50. Формула (2) и порядок подгруппы для промежуточного индекса. -/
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

variable {L : IntermediateField K M}

structure FieldChain (L : IntermediateField K M) (D F₁ F₀ : IntermediateField k M) : Prop where
  inside : D ≤ L.restrictScalars k ⊔ F₁
  full : F₁ ⊓ L.restrictScalars k = K
  base : K ≤ F₁
  fixed : extensionDegree (F₁ ⊓ D) D = Nat.card A7
  middle : K ⊔ (F₁ ⊓ D) ≤ F₁ ⊓ (L.restrictScalars k ⊔ D)
  index : ∃ H : Subgroup A7, extensionDegree (K ⊔ (F₁ ⊓ D))
    (F₁ ⊓ (L.restrictScalars k ⊔ D)) = Nat.card H
  composite_eq : (F₁ ⊓ (L.restrictScalars k ⊔ D)) ⊔ L.restrictScalars k = L.restrictScalars k ⊔ D
  cubic : extensionDegree (F₁ ⊓ (L.restrictScalars k ⊔ D)) F₁ ≤ 3
  last : F₁ ≤ F₀
  quadratics : ThreeQuadratics F₁ F₀
  eight : extensionDegree F₁ F₀ ∣ 8

variable [IsGalois K L]

set_option maxHeartbeats 850000 in
theorem field_chain [CharZero k] [CharZero M] [IsAlgClosed M] [Algebra.IsAlgebraic K M]
    (ρ : A7 ≃* (L ≃ₐ[K] L)) (X : Label → L) (hp : PermutesSeven ρ X)
    (hX : ∀ i, (X i).val = x i) (hx : RootLabels a b c x) (hk : coeffField k a b c ≤ K)
    (hm : coordinates K (entries B) ⊓ L.restrictScalars k = K)
    (ha : PairedAction (coordinates K (entries B)) x t) (h₃ : crossRank k x = 3)
    (he : GraphEq x y B.a B.b B.c B.e) (h : RightChoice k (squared y) t d r)
    (hy : Function.Injective (squared y)) (hr : 3 ≤ crossRank k (squared y)) :
    FieldChain L (crossField k t) (coordinates K (branchQuad B))
      (enlarge (coordinates K (entries B)) d) := by
  let R := L.restrictScalars k
  let D := crossField k t
  let C := R ⊔ D
  let F₁ := coordinates K (branchQuad B)
  have hl : ∀ i, x i ∈ R := by intro i;rw [← hX];exact (X i).property
  have hd : D ≤ R ⊔ F₁ := critical_contains (B := B) (base_le L) hl hx.inj hy he hr h
  have hi : K ≤ F₁ := base_coordinates K _
  have hf : F₁ ≤ coordinates K (entries B) := critical_le K B
  have hm' := smaller_inter hm hi hf
  have ht := h.inj hy
  obtain ⟨hc,hn⟩ := compare_compositum ρ X hp hX hi hm' (ha.lower hf) hx.inj ht hd
  letI : Algebra.IsAlgebraic C M := ⟨fun v =>
    IsAlgebraic.tower_top_of_subalgebra_le (show K.toSubalgebra ≤ C.toSubalgebra from
      (base_le L).trans le_sup_left) (show IsAlgebraic K v from Algebra.IsAlgebraic.isAlgebraic v)⟩
  have hw : R ≤ C := le_sup_left
  have hb : extensionDegree C F₁ ≤ 3 := (critical_cubic (B := B) ((base_le L).trans hw)
    (fun i => hw (hl i)) (show D ≤ C from le_sup_right) hx.inj h₃ hy he h ha.joint).2
  obtain ⟨heq,hq,h8⟩ := frame_eight (B := B) hx hk he h hy hr
  letI := stage_galois L hi
  obtain ⟨π,hπ⟩ := stage_action ρ X hp hi hm'
  have hu : D ≤ (stageField L F₁).restrictScalars k := by
    rw [stageField_eq,sup_comm]
    exact hd
  obtain ⟨hg,hgal,⟨φ⟩⟩ := fixed_cross π (X := stageValue L F₁ ∘ X) hπ hX
    (ha.lower hf) hx.inj ht hu
  obtain ⟨hmid,hidx⟩ := middle_index ρ hi hm' hc φ
  exact ⟨hd,hm',hi,hg,hmid,hidx,hc,hn.le.trans hb,hf.trans_eq heq.symm,hq,h8⟩

end Septic.Descent
