import Septic.NinetyAvoid

/-! Записка 52. Две образующие без общих нулей и точная степень отношения. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {F : Type} [Field F] [Algebra F k] [Algebra F M] [IsScalarTower F k M]
    {B : Layers l s} {U : Submodule F M}

def Pencil (B : Layers l s) (x y : M) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ x ∈ B.sections ∧ y ∈ B.sections ∧
  ∀ w : Place k M, Reaches B w x ∨ Reaches B w y

variable [CharZero M] [IsAlgClosed k] (h : CurveField k M)

include h in
theorem section_zero (B : Layers l s) (x : M) :
    ∃ w : Place k M, placeOrder w.val x + B.coeff w.val ≠ 0 := by
  by_contra! hh
  obtain ⟨S,hS,_,he⟩ := B.degree_section h x
  have hh' : ∑ v ∈ S, (placeOrder v x + B.coeff v) = 0 :=
    sum_eq_zero fun v hv => hh ⟨v,hS v hv⟩
  omega

include h in
theorem Generates.partner [Infinite F] (H : Generates B U) (hx : x ∈ U) (hn : x ≠ 0) :
    ∃ y ∈ U, Pencil B x y := by
  obtain ⟨S,hS,hs,_⟩ := B.degree_section h x
  let q : S → Place k M := fun v => ⟨v.val,hS v v.property⟩
  obtain ⟨y,hy,hq⟩ := H.avoid q
  have hm (w : Place k M) (hw : placeOrder w.val x + B.coeff w.val ≠ 0) :
      Reaches B w y := hq ⟨w.val,hs w hw⟩
  obtain ⟨w,hw⟩ := section_zero h B x
  refine ⟨y,hy,hn,(reaches_iff.mp (hm w hw)).1,H.bounded x hx,H.bounded y hy,?_⟩
  intro p
  by_cases hp : placeOrder p.val x + B.coeff p.val = 0
  · exact .inl (reaches_iff.mpr ⟨hn,hp⟩)
  exact .inr (hm p hp)

omit [CharZero M] [IsAlgClosed k] in
theorem Pencil.pole (H : Pencil B x y) (w : Place k M) :
    (poleOrder w.val (y/x) : ℤ) = placeOrder w.val x + B.coeff w.val := by
  have hx := (B.section_iff H.1).mp H.2.2.1 w
  have hy := (B.section_iff H.2.1).mp H.2.2.2.1 w
  have hh := H.2.2.2.2 w
  rw [reaches_iff,reaches_iff] at hh
  rw [poleOrder,order_div w.val H.2.1 H.1]
  omega

include h in
theorem Pencil.degree (H : Pencil B x y) :
    Transcendental k (y/x) ∧ finrank k⟮y/x⟯ M = 90 := by
  obtain ⟨w,hw⟩ := section_zero h B x
  have ht : Transcendental k (y/x) := by
    apply w.property.transcendental
    intro he
    have hh := H.pole w
    rw [poleOrder,he] at hh
    omega
  obtain ⟨S,hS,hs,he⟩ := B.degree_section h x
  obtain ⟨T,hT,hc⟩ := h.support {y/x}
  have hv : ∀ v ∈ S ∪ T, CurvePlace k v := fun v hv =>
    (mem_union.mp hv).elim (hS v) (hT v)
  have hu : Supported k (S ∪ T) (y/x) := fun v hv hn =>
    mem_union_right _ (hc _ (mem_singleton_self _) v hv hn)
  refine ⟨ht,?_⟩
  rw [← h.degree hv hu ht,mapDegree]
  apply Nat.cast_injective (R:=ℤ)
  rw [Nat.cast_sum]
  push_cast
  have heq : ∑ v ∈ S ∪ T, (poleOrder (id v) (y/x) : ℤ) =
      ∑ v ∈ S ∪ T, (placeOrder v x + B.coeff v) :=
    sum_congr rfl fun v hv' => H.pole ⟨v,hv v hv'⟩
  have he' : ∑ v ∈ S ∪ T, (placeOrder v x + B.coeff v) = 90 :=
    (sum_subset subset_union_left (fun v hv' hn =>
      not_ne_iff.mp fun hh => hn (hs ⟨v,hv v hv'⟩ hh))).symm.trans he
  exact heq.trans he'

end Septic.Ninety
