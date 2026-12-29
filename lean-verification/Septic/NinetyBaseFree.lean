import Septic.NinetyRealization

/-! Записка 52. Безусловное существование свободной от базисных точек системы степени 90 на кривой рода 136. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}

def FreeSeries (B : Layers l s) : Prop :=
  (∑ v ∈ B.support, B.coeff v = 90) ∧
  (∀ (g : M ≃ₐ[k⟮s⟯] M) (w : Place k M), B.coeff (g • w).val = B.coeff w.val) ∧
  (∃ x ∈ B.sections, x ≠ 0) ∧
  ∀ w : Place k M, ∃ y ∈ B.sections, y ≠ 0 ∧ placeOrder w.val y + B.coeff w.val = 0

variable [CharZero k] [CharZero M] [IsAlgClosed k] (m : Model l s z)

include m in
theorem Model.free_series (B : Layers l s) : FreeSeries B := by
  have he := (wedge_realizes (k:=k)).section_exists m B (by have := wedge_euler; omega)
  obtain ⟨x,hx,hn⟩ := he
  exact ⟨B.degree,B.invariant_coeff,⟨x,hx,hn⟩,m.free B hn hx⟩

include m in
theorem Model.effective (B : Layers l s) :
    ∃ (x : M) (S : Finset (Valuation M ℤᵐ⁰)), x ≠ 0 ∧
      (∀ w : Place k M, 0 ≤ placeOrder w.val x + B.coeff w.val) ∧
      (∀ v ∈ S, CurvePlace k v) ∧
      (∀ w : Place k M, placeOrder w.val x + B.coeff w.val ≠ 0 → w.val ∈ S) ∧
      ∑ v ∈ S, (placeOrder v x + B.coeff v) = 90 := by
  obtain ⟨x,hx,hn⟩ := (m.free_series B).2.2.1
  obtain ⟨S,hS,ht,he⟩ := B.degree_section m.properties.1 x
  exact ⟨x,S,hn,(B.section_iff hn).mp hx,hS,ht,he⟩

omit [CharZero M] in
theorem example_series (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ (l : k) (L : IntermediateField k (Ambient k)) (t : L) (u : Label → L)
      (B : Layers l t), (t : Ambient k) = coordinate k ∧ Model l t u ∧
      FullCover k t u ∧ gapGenus k L = 136 ∧ FreeSeries B := by
  obtain ⟨l,L,t,u,he,hm,hf⟩ := example_field k
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨B⟩ := hm.layers
  exact ⟨l,L,t,u,B,he,hm,hf,hm.genus,hm.free_series B⟩

end Septic.Ninety
