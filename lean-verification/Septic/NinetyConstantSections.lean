import Septic.NinetyConstantPlaces

/-! Записка 52. Сечения исходной кривой сохраняют свободу от базисных точек над новыми константами. -/
namespace Septic.Ninety
open Finset Polynomial IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {l : k} {s x y : M}
    {z : Label → M} {v : Valuation M ℤᵐ⁰}
open Pic
variable {w : Place k M} {a b : k}
variable {K N : Type} [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N]
    [IsScalarTower k K N] {j : M →ₐ[k] N} {q : Place K N} {u : Label → N}
    [IsAlgClosed k] [CharZero k] [CharZero M] [IsAlgClosed K] [CharZero K] [CharZero N]
    (m : Model l s z) (m' : Model (algebraMap k K l) (j s) u)
variable (B : Layers l s) (D : Layers (algebraMap k K l) (j s))

omit [CharZero k] [CharZero M] [CharZero K] [CharZero N] [IsAlgClosed k] [IsAlgClosed K] in
theorem extended_coeff (hw : ∀ x, q.val (j x) = w.val x) :
    D.coeff q.val = B.coeff w.val := by
  have hb : algebraMap k K (branch l) = branch (algebraMap k K l) := by simp [branch,map_ofNat]
  have hs (a : k) : q.val (algebraMap K N (algebraMap k K a) - j s) =
      w.val (algebraMap k M a - s) := by rw [← shift_image (K:=K) j a s,hw]
  have h₂ : q.val ∈ D.two ↔ w.val ∈ B.two := by
    rw [D.two_mem,B.two_mem,and_iff_right q.property,and_iff_right w.property,← hb,hs]
  have h₄ : q.val ∈ D.four ↔ w.val ∈ B.four := by
    have hh := hs 0
    rw [map_zero] at hh
    rw [D.four_mem,B.four_mem,and_iff_right q.property,and_iff_right w.property,hh]
  have h₇ : q.val ∈ D.seven ↔ w.val ∈ B.seven := by
    rw [D.seven_mem,B.seven_mem,and_iff_right q.property,and_iff_right w.property,
      placeOrder,hw,placeOrder]
  simp only [Layers.coeff,h₂,h₄,h₇]

omit [CharZero k] [CharZero M] [CharZero K] [CharZero N] [IsAlgClosed k] [IsAlgClosed K] in
theorem trivial_coeff (ht : Transcendental k s) (h : TrivialOn q j) :
    D.coeff q.val = 0 := by
  have hs (a : k) : q.val (algebraMap K N (algebraMap k K a) - j s) = 1 := by
    rw [← shift_image (K:=K) j a s]
    exact h _ (sub_ne_zero.mpr fun he => ht (he ▸ isAlgebraic_algebraMap a))
  have h₂ : q.val ∉ D.two := by
    have hh := hs (branch l)
    rw [show algebraMap k K (branch l) = branch (algebraMap k K l) by simp [branch,map_ofNat]] at hh
    exact fun hx => ((D.two_mem _).mp hx).2.ne hh
  have h₄ : q.val ∉ D.four := by
    have hh := hs 0
    rw [map_zero] at hh
    exact fun hx => ((D.four_mem _).mp hx).2.ne hh
  have h₇ : q.val ∉ D.seven := fun hx => ((D.seven_mem _).mp hx).2.ne
    (order_of_unit _ (h _ (fun he => ht (he.symm ▸ isAlgebraic_zero))))
  simp [Layers.coeff,h₂,h₄,h₇]

include m m' in
theorem section_extended (hx : x ∈ B.sections) : j x ∈ D.sections := by
  intro q
  rcases restrict_constants_place m m' q with h|⟨w,hw⟩
  · rw [trivial_coeff D m.trans h,WithZero.exp_zero]
    by_cases hn : x = 0
    · rw [hn,map_zero,map_zero]; exact zero_le'
    exact (h x hn).le
  rw [extended_coeff B D hw,hw]
  exact hx w

include m m' in
theorem extended_free (q : Place K N) :
    ∃ x ∈ B.sections, x ≠ 0 ∧ placeOrder q.val (j x) + D.coeff q.val = 0 := by
  rcases restrict_constants_place m m' q with h|⟨w,hw⟩
  · obtain ⟨x,hx,hn⟩ := (m.free_series B).2.2.1
    exact ⟨x,hx,hn,by rw [trivial_coeff D m.trans h,order_of_unit _ (h x hn),add_zero]⟩
  obtain ⟨x,hx,hn,he⟩ := (m.free_series B).2.2.2 w
  exact ⟨x,hx,hn,by rw [extended_coeff B D hw,placeOrder,hw]; exact he⟩

end Septic.Ninety
