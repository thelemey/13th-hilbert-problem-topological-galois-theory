import Septic.DiagramMaps
import Septic.JetQuotient

/-! Записка 47. Сопоставление определителей и переход
обратимости от вычетов к кольцу струй. -/
namespace Septic.Diagram
open Polynomial
variable {k M F : Type} [Field k] [Field M] [Field F] [Algebra k M] {V : ValuationSubring M}
    {j : F →+* Resid V} {d : Fin 3 → Derivation k M M}
    {x y z : M} {X' Y' Z' : Tangent F}
    {u v : Seven M} {U W : Seven (Tangent F)}

theorem matched_seven (h : ∀ i, JetMatch V j d (u i) (U i)) :
    ∃ r : Seven (Tangent V), jetMap V.subtype ∘ r = recordJet d ∘ u ∧
      jetMap (IsLocalRing.residue V) ∘ r = jetMap j ∘ U := by
  choose r hr he using h
  exact ⟨r,funext hr,funext he⟩

theorem input_match (hu : ∀ i, JetMatch V j d (u i) (U i))
    (hv : ∀ i, JetMatch V j d (v i) (W i)) :
    JetMatch V j d (inputBlock u v).det (inputBlock U W).det := by
  obtain ⟨r,hr,hr'⟩ := matched_seven hu
  obtain ⟨s,hs,hs'⟩ := matched_seven hv
  exact ⟨(inputBlock r s).det,by rw [input_det_map,hr,hs,input_det_map],
    by rw [input_det_map,hr',hs',input_det_map]⟩

theorem block_unit {r s : Seven (Tangent V)}
    (hr : jetMap (IsLocalRing.residue V) ∘ r = jetMap j ∘ U)
    (hs : jetMap (IsLocalRing.residue V) ∘ s = jetMap j ∘ W)
    (h : (inputBlock U W).det.fst ≠ 0) : IsUnit (inputBlock r s).det :=
  unit_of_scalar (V := V) (j := j) (X' := (inputBlock U W).det)
    (by rw [input_det_map,hr,hs,input_det_map]) h

theorem mapped_block_unit {A B : Type} [CommRing A] [CommRing B]
    {r s : Seven A} (h : IsUnit (inputBlock r s).det) (φ : A →+* B) :
    IsUnit (inputBlock (φ ∘ r) (φ ∘ s)).det := by
  rw [← input_det_map]
  exact h.map φ

end Septic.Diagram
