import Septic.QuarticWeights

/-! Записка 47. Любая замена однородных координат, в том числе
переносящая отмеченную точку на бесконечность, сохраняет μ и j. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {P Q : Quartic M}
    {a b c d x y : M}

theorem changes_upper (Q : Quartic M) (a b : M) (hd : d ≠ 0) :
    ∃ P, ChangesQ Q P (fun x y => a*x+b*y) (fun _ y => d*y) (a*d) := by
  have ht := (changes_shift Q (b/d)).comp (changes_diagonal _ a d)
  have he : (fun x y => a*x + b/d*(d*y)) = (fun x y => a*x + b*y) := by
    funext x y; rw [← mul_assoc,div_mul_cancel₀ _ hd]
  rw [one_mul,he] at ht
  exact ⟨_,ht⟩

theorem changes_projective (Q : Quartic M) (hn : a*d-b*c ≠ 0) :
    ∃ P, ChangesQ Q P (fun x y => a*x+b*y) (fun x y => c*x+d*y) (a*d-b*c) := by
  by_cases hc : c = 0
  · subst c
    simp only [mul_zero,sub_zero,zero_mul,zero_add] at hn ⊢
    exact changes_upper Q a b (right_ne_zero_of_mul hn)
  let s := (b*c-a*d)/c
  have h := ((changes_shift Q (a/c)).comp (changes_diagonal _ s 1)).comp (changes_flip _)
  obtain ⟨P,hP⟩ := changes_upper c d (one_ne_zero : (1 : M) ≠ 0) (Q := flipQ
    (diagonalQ (shiftQ Q (a/c)) s 1))
  have ht := h.comp hP
  have hf : (fun x y => s*y+a/c*(c*x+d*y)) = (fun x y => a*x+b*y) := by
    funext x y
    unfold s
    field_simp
    ring
  have he : s*(-1)*c = a*d-b*c := by unfold s; field_simp; ring
  simp only [one_mul,mul_one,hf,he] at ht
  exact ⟨P,ht⟩

variable {f g : M → M → M} {e : M}

theorem ChangesQ.den (h : ChangesQ Q P f g e) : jDen P = e^12 * jDen Q := by
  rw [jDen,jDen,h.I,h.J]; ring

theorem ChangesQ.j (h : ChangesQ Q P f g e) (he : e ≠ 0) :
    jInvariant P = jInvariant Q := by
  rw [jInvariant,jInvariant,h.den,h.I,show 6912 * (e^4 * invariantI Q)^3 =
    e^12*(6912 * invariantI Q^3) by ring,mul_div_mul_left _ _ (pow_ne_zero _ he)]

theorem ChangesQ.mu (h : ChangesQ Q P f g e) (he : e ≠ 0) (x y : M) :
    binaryMu P x y = binaryMu Q (f x y) (g x y) := by
  rw [binaryMu,binaryMu,h.hess,h.value,h.I,mul_pow,← pow_mul,
    show (2:ℕ)*2 = 4 from rfl,mul_assoc,mul_div_mul_left _ _ (pow_ne_zero _ he)]

end Septic.Diagram
