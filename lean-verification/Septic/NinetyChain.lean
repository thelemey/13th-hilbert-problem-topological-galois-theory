import Septic.NinetyData
import Septic.NinetyZeroAt
import Septic.NinetyUpperArithmetic
import Septic.CompressionStage

/-! Записка 52. Точное поле нуля и критической пары. Полная цепочка полей и согласование правой семёрки с образующим прямой U. -/
namespace Septic.Ninety
open IntermediateField Module Descent Diagram
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [CharZero Ω] [Algebra k Ω]
    {K E F : IntermediateField k Ω} {L : IntermediateField K Ω}
    {x y t : Label → Ω} {a b c d : Ω} {B : Quarter.Frame Ω}

structure Solution (L : IntermediateField K Ω) (x t : Label → Ω)
    (B : Quarter.Frame Ω) : Prop where
  normal : NormalSign (coordinates K (entries B)) x t
  zero : TraceZero (coordinates K (entries B)) x t
  full : coordinates K (entries B) ⊓ L.restrictScalars k = K
  paired : PairedAction (coordinates K (entries B)) x t
  chain : FieldChain L (crossField k t) (coordinates K (branchQuad B)) (coordinates K (entries B))
  frame : ∃ (y : Label → Ω) (d : Ω), d ∈ coordinates K (entries B) ∧
    GraphEq x y B.a B.b B.c B.e ∧ RightChoice k (squared y) t d 1 ∧
    Function.Injective (squared y) ∧ 3 ≤ crossRank k (squared y)

variable [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω] [IsGalois K L]

set_option maxHeartbeats 600000 in
theorem solution (ρ : A7 ≃* (L ≃ₐ[K] L)) (X : Label → L) (hp : PermutesSeven ρ X)
    (hX : ∀ i, (X i).val = x i) (hx : RootLabels a b c x) (hk : coeffField k a b c ≤ K)
    (hr : crossRank k x = 3) (ht : Algebra.trdeg k Ω = 3) (hK : Algebra.trdeg k K = 3)
    (hf : K ≤ F) (hm : F ⊓ L.restrictScalars k = K) (ha : PairedAction F x t)
    (h : NormalSign F x t) :
    ∃ B : Quarter.Frame Ω, coordinates K (entries B) ≤ F ∧ Solution L x t B := by
  letI := algebraic_after_three hK ht
  obtain ⟨B,y,d,hb,hd,he,hc,hi,hu,hn⟩ := normal_data hx hk hf ha h
  let R := coordinates K (entries B)
  have hl : K ≤ R := base_coordinates K _
  have hm' := smaller_inter hm hl hb
  have ht' : Algebra.trdeg k R = 3 := le_antisymm
    ((trdeg_le_of_injective R.val R.val.injective).trans ht.le)
    (hK.ge.trans (trdeg_le_of_injective (inclusion hl) (inclusion hl).injective))
  letI := algebraic_after_three ht' ht
  have hg := field_chain (B:=B) ρ X hp hX hx hk hm' (ha.lower hb) hr he hc hi hu
  have hh : enlarge R d = R := le_antisymm (enlarge_le le_rfl hd) (le_enlarge R d)
  rw [show enlarge (coordinates K (entries B)) d = R from hh] at hg
  exact ⟨B,hb,hn,zero_at ρ X hp hX hx.inj hl hm' ht' hn,hm',ha.lower hb,hg,y,d,hd,he,hc,hi,hu⟩

end Septic.Ninety
