import Septic.PriceSevenCycle
import Septic.CurveIndexHurwitzOrders
import Septic.CurveIndexHurwitzSize
import Septic.PolynomialCriterion
import Septic.Simple

/-! Записка 04. §5. Исключение обеих порождающих троек с произведением единица. -/
namespace Septic.CurveIndex
open Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {a b c g : Perm Label} {i j u v : Label}
open Threshold.Fano
open QuarticMotion
variable {r s t : A7}

theorem pair_generates (he : r*s*t = 1)
    (hg : Subgroup.closure ({r,s,t} : Set A7) = ⊤) :
    A7 ≤ generatedPair r.val s.val := by
  let J := generatedPair r.val s.val
  have hh : Subgroup.closure ({r,s,t} : Set A7) ≤ J.comap A7.subtype := by
    apply (Subgroup.closure_le _).mpr
    have hr : r.val ∈ J := Subgroup.subset_closure (by simp)
    have hs : s.val ∈ J := Subgroup.subset_closure (by simp)
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact hr
    · exact hs
    rw [show x = (r*s)⁻¹ from (eq_inv_of_mul_eq_one_right he)]
    exact J.inv_mem (J.mul_mem hr hs)
  rw [hg] at hh
  intro g h
  exact hh (show (⟨g,h⟩ : A7) ∈ (⊤ : Subgroup A7) from trivial)

theorem triple_transitive (he : r*s*t = 1)
    (hg : Subgroup.closure ({r,s,t} : Set A7) = ⊤) :
    IsPretransitive (generatedPair r.val s.val) Label := by
  constructor
  intro i j
  obtain ⟨g,h⟩ := moveLabel i j
  exact ⟨⟨g.val,pair_generates he hg g.property⟩,h⟩

theorem order_237 (hr : orderOf r = 2) (hs : orderOf s = 3) (ht : orderOf t = 7)
    (he : r*s*t = 1) : Nat.card (generatedPair r.val s.val) ≤ 168 := by
  have hm : t.val ∈ generatedPair r.val s.val := by
    rw [show t = (r*s)⁻¹ from (eq_inv_of_mul_eq_one_right he)]
    exact Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp)))
  have hd : 7 ∣ Nat.card (generatedPair r.val s.val) := by
    have hh := orderOf_dvd_natCard (⟨t.val,hm⟩ : generatedPair r.val s.val)
    rw [← Subgroup.orderOf_coe] at hh
    change orderOf t.val ∣ _ at hh
    rwa [Subgroup.orderOf_coe,ht] at hh
  exact (two_three_size hr hs (Price.transitive_of_seven hd)).trans fano_size.le

theorem no_237 (hr : orderOf r = 2) (hs : orderOf s = 3) (ht : orderOf t = 7)
    (he : r*s*t = 1) : Subgroup.closure ({r,s,t} : Set A7) ≠ ⊤ := by
  intro hg
  let f : A7 → generatedPair r.val s.val := fun a => ⟨_,pair_generates he hg a.property⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun x : generatedPair r.val s.val => x.val) h)
  have hh := (Nat.card_le_card_of_injective f hf).trans (order_237 hr hs ht he)
  rw [order_A7] at hh
  omega

theorem no_256 (hr : orderOf r = 2) (hs : orderOf s = 5) (ht : orderOf t = 6)
    (he : r*s*t = 1) : Subgroup.closure ({r,s,t} : Set A7) ≠ ⊤ := by
  intro hg
  have hh := two_five_product hr hs (triple_transitive he hg)
  rw [show r*s = t⁻¹ from eq_inv_of_mul_eq_one_left he,orderOf_inv,ht] at hh
  omega

end Septic.CurveIndex
