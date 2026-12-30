import Septic.PriceCutCastel
import Septic.PriceCutEquiv
import Septic.PriceCutModel

/-! Записка 58. §8. Кастельнуово для бирациональной системы координат без вспомогательных полей в предположениях. -/
namespace Septic.Price
open Finset Module IntermediateField
open scoped Classical WithZero IntermediateField
variable {k U D : Type} [Field k] [Field U] [Field D] [Algebra k U] [Algebra k D]
    {n : ℕ} {f : Fin n → U} {v : Valuation U ℤᵐ⁰} {z : U}

set_option maxHeartbeats 800000 in
theorem castel_coordinates [IsAlgClosed k] [CharZero U] {r : ℕ} {q : Fin n}
    (hc : CurveField k U) (hg : adjoin k (Set.range f) = ⊤)
    (ha : Transcendental k (f q)) (hr : 2 ≤ r) (hw : r+1 ≤ finrank k (cutSpan k f)) :
    ∃ z ∈ cutSpan k f, Transcendental k z ∧
      (∀ a ∈ cutSpan k f, ∀ w : Point k U, w.val a ≤ max 1 (w.val z)) ∧
      2 * gapGenus k U ≤ castelFormula (finrank k⟮z⟯ U) r := by
  obtain ⟨M,hM,hk,h₀,D,e,t,ht,hm⟩ := cut_model k U n
  have hg' : adjoin k (Set.range (e ∘ f)) = ⊤ := by
    rw [Set.range_comp];exact adjoin_equiv e hg
  have ha' : Transcendental k ((e ∘ f) q) :=
    fun h => ha ((isAlgebraic_algHom_iff e.toAlgHom e.injective).mp h)
  obtain ⟨b,hb,hb',hs,hh⟩ := cut_castel (curve_equiv e hc) ht hm hg' ha' hr
    (hw.trans_eq (cutSpan_equiv e f).symm)
  obtain ⟨z,rfl⟩ := e.surjective b
  refine ⟨z,(cutSpan_mem_equiv e f z).mp hb,fun h => hb' (h.algHom e.toAlgHom),?_,?_⟩
  · intro a ha w
    have hu := hs (e a) ((cutSpan_mem_equiv e f a).mpr ha) ⟨_,place_pull e.symm w.property⟩
    change w.val (e.symm (e a)) ≤ max 1 (w.val (e.symm (e z))) at hu
    simpa only [e.symm_apply_apply] using hu
  rw [genus_equiv e,pencil_equiv e z]
  exact hh

end Septic.Price
