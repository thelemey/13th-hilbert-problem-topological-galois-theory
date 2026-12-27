import Septic.FiniteFrame
import Septic.MovingFraction

/-! Записка 45, §2. Приводим семь точек к координатам в поле
двойных отношений, делая конечными также образы нуля и бесконечности. -/
namespace Septic
open IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {x : Label → M}

private theorem avoid_column {a c r : M} (h : c = 0 → a ≠ 0) (hr : r ≠ a/c) :
    a-r*c ≠ 0 := by
  by_cases hc : c = 0
  · simpa [hc] using h hc
  exact sub_ne_zero.mpr (fun he => hr ((eq_div_iff hc).mpr he.symm))

theorem finite_branch_frame (k : Type) [Field k] [CharZero k] [Algebra k M]
    (hi : Function.Injective x) :
    ∃ (t : Label → M) (a b c d : M), (∀ i, t i ∈ crossField k x) ∧
      Function.Injective t ∧ a*d-b*c ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ GraphEq x t a b c d := by
  let D := crossField k x
  obtain ⟨y,hy,⟨a,b,c,d,hn,h⟩⟩ := finite_frame k hi
  let w := algebraMap D M ∘ y
  let s := insert (a/c) (insert (b/d) (Set.range w))
  have hs : s.Finite := ((Set.finite_range w).insert _).insert _
  letI : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  letI : Infinite D := Infinite.of_injective _ (algebraMap k D).injective
  obtain ⟨u,hu⟩ := (hs.preimage (algebraMap D M).injective.injOn).exists_notMem
  let r := algebraMap D M u
  have hr : r ≠ a/c ∧ r ≠ b/d ∧ r ∉ Set.range w := by
    change r ∉ s at hu
    simpa [s] using hu
  have hc : a-r*c ≠ 0 := avoid_column (fun he ha => hn (by simp [he,ha])) hr.1
  have hd : b-r*d ≠ 0 := avoid_column (fun he hb => hn (by simp [he,hb])) hr.2.1
  have hw (i) : w i-r ≠ 0 := sub_ne_zero.mpr (fun he => hr.2.2 ⟨i,he⟩)
  refine ⟨fun i => (w i-r)⁻¹,c,d,a-r*c,b-r*d,fun i => ?_,?_,?_,hc,hd,fun i => ?_⟩
  · exact D.inv_mem (D.sub_mem (y i).property u.property)
  · intro i j he
    exact hy ((algebraMap D M).injective (sub_left_inj.mp (inv_injective he)))
  · intro he
    apply hn
    linear_combination -he
  · have he : (a-r*c)*x i+(b-r*d) = (c*x i+d)*(w i-r) := by
      have h_i : (c*x i+d)*w i = a*x i+b := h i
      linear_combination -h_i
    rw [he,mul_inv_cancel_right₀ (hw i)]

end Septic
