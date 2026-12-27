import Septic.LogMotion

/-! Записка 48. Умножение всей семёрки на общий ненулевой
скаляр и возведение в квадрат сохраняют пространство W. -/
namespace Septic
open Module IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {v z : Label → M}

theorem logSpan_scale (k : Type) [Field k] [Algebra k M] {r : M} (hr : r ≠ 0)
    (hn : ∀ i, v i ≠ 0) : logSpan k (fun i => r*v i) = logSpan k v := by
  have he (d : Derivation k M M) (i) :
      d (r*v i)/(r*v i) = d (v i)/v i + d r/r := by
    rw [d.leibniz,smul_eq_mul,smul_eq_mul]
    have hi := hn i
    field_simp
  ext w
  rw [mem_logSpan,mem_logSpan]
  constructor
  · rintro ⟨d,a,h⟩
    exact ⟨d,d r/r+a,fun i => by rw [h,he,add_assoc]⟩
  · rintro ⟨d,a,h⟩
    exact ⟨d,a-d r/r,fun i => by rw [h,he]; ring⟩

theorem logSpan_square (k : Type) [Field k] [Algebra k M] [CharZero M]
    (v : Label → M) : logSpan k (fun i => v i ^ 2) = logSpan k v := by
  have he (d : Derivation k M M) (u : M) : d (u^2)/u^2 = 2*(d u/u) := by
    by_cases h : u = 0
    · simp [h]
    rw [sq,d.leibniz,smul_eq_mul]
    field_simp
    ring
  ext w
  rw [mem_logSpan,mem_logSpan]
  constructor
  · rintro ⟨d,a,h⟩
    refine ⟨(2:M) • d,a,fun i => ?_⟩
    rw [h,he,Derivation.smul_apply,smul_eq_mul,mul_div_assoc]
  · rintro ⟨d,a,h⟩
    refine ⟨(2:M)⁻¹ • d,a,fun i => ?_⟩
    rw [h,he,Derivation.smul_apply,smul_eq_mul,mul_div_assoc,mul_inv_cancel_left₀ two_ne_zero]

theorem logSpan_root [CharZero M] (k : Type) [Field k] [Algebra k M]
    {r : M} (hr : r ≠ 0) (hn : ∀ i, z i ≠ 0) (he : ∀ i, v i ^ 2 = r*z i) :
    logSpan k v = logSpan k z := by
  rw [← logSpan_square k v,funext he,logSpan_scale k hr hn]

end Septic
