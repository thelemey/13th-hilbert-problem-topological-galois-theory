import Septic.PriceShortSpectrum

/-! Записка 04. §4. Вычитание одной полной орбиты из инвариантного эффективного дивизора. -/
namespace Septic.CurveIndex
open Finset MulAction Price
open scoped Classical
variable {X H : Type} [Group H] [Finite H] [MulAction H X] {m : ℕ}

theorem remove_orbit (h : Realized H X m) (hp : 0 < m) :
    ∃ (x : X) (r : ℕ), m = Nat.card (orbit H x) + r ∧ Realized H X r := by
  obtain ⟨f,S,hf,hs,rfl⟩ := h
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  let O := orbit H x
  letI : Finite O := Finite.finite_mulAction_orbit x
  letI := Fintype.ofFinite O
  let T := O.toFinset
  let a (y : X) : ℕ := if y ∈ T then 1 else 0
  have he (y) (hy : y ∈ T) : f y = f x := by
    obtain ⟨g,rfl⟩ := Set.mem_toFinset.mp hy
    exact hf g _
  have ht : T ⊆ S := fun y hy => hs y (by rw [he y hy];omega)
  have hc : ∑ y ∈ S, a y = Nat.card (orbit H x) := by
    have hh := sum_subset (f:=a) ht (fun y _ hy => if_neg hy)
    rw [← hh,sum_congr rfl (fun y hy => show a y = 1 from if_pos hy)]
    simp [T,O,Nat.card_eq_fintype_card]
  let b (y : X) := f y - a y
  refine ⟨x,∑ y ∈ S, b y,?_,b,S,?_,fun y hy => hs _ (Nat.pos_of_ne_zero (by unfold b at hy;omega)),rfl⟩
  · rw [← hc,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    symm
    apply Nat.add_sub_of_le
    unfold a
    split
    · next hy => rw [he y hy];omega
    exact Nat.zero_le _
  intro g y
  have hu : g • y ∈ T ↔ y ∈ T := by
    simp only [T,Set.mem_toFinset,O]
    constructor
    · rintro ⟨r,hr⟩
      change r • x = g • y at hr
      exact ⟨g⁻¹*r,by change (g⁻¹*r) • x = y;rw [mul_smul,hr,inv_smul_smul]⟩
    rintro ⟨r,rfl⟩
    exact ⟨g*r,mul_smul _ _ _⟩
  simp only [b,hf,a,hu]

end Septic.CurveIndex
