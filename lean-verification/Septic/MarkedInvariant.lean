import Septic.CubicProportional

/-! Записка 47, §5. Множество ветвления и отмеченная точка
задают j и μ. Сравнение форм не требует выбора порядка корней. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R] {M : Type} [Field M] {P Q : Quartic M}
    {a b c d x y : M}

theorem scalar_invariants {s : M} (hs : s ≠ 0) (h : ∀ i, P i = s * Q i) (x y : M) :
    jInvariant P = jInvariant Q ∧ binaryMu P x y = binaryMu Q x y := by
  have hi : invariantI P = s^2*invariantI Q := by simp [invariantI,h]; ring
  have hj : invariantJ P = s^3*invariantJ Q := by simp [invariantJ,h]; ring
  have hd : jDen P = s^6*jDen Q := by rw [jDen,jDen,hi,hj]; ring
  have he : binaryQ P x y = s*binaryQ Q x y := by simp [binaryQ,h]; ring
  have hf : binaryQ (hessianQ P) x y = s^2*binaryQ (hessianQ Q) x y := by
    simp [binaryQ,hessianQ,h]; ring
  constructor
  · rw [jInvariant,jInvariant,hd,hi,show 6912 * (s^2 * invariantI Q)^3 =
      s^6*(6912 * invariantI Q^3) by ring,mul_div_mul_left _ _ (pow_ne_zero _ hs)]
  · rw [binaryMu,binaryMu,hi,he,hf,mul_pow,mul_pow,show
      s^2 * invariantI Q * (s^2 * binaryQ Q x y ^ 2) =
      (s^2)^2 * (invariantI Q * binaryQ Q x y ^ 2) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ hs))]

theorem cubic_changes (Q : Quartic M) (r : M) :
    ChangesQ Q (cubicChart Q r) (fun x y => y+r*x) (fun x _ => x) (1*(-1)) :=
  (changes_shift Q r).comp (changes_flip _)

theorem cubic_mu (Q : Quartic M) (r x y : M) :
    binaryMu (cubicChart Q r) y (x-r*y) = binaryMu Q x y := by
  rw [(cubic_changes Q r).mu (by simp),sub_add_cancel]

theorem same_branch [IsAlgClosed M] (hq : jDen Q ≠ 0) (hp : jDen P ≠ 0)
    (h : ∀ u v, binaryQ Q u v = 0 → binaryQ P u v = 0) (x y : M) :
    jInvariant P = jInvariant Q ∧ binaryMu P x y = binaryMu Q x y := by
  obtain ⟨r,hr⟩ := quartic_root hq
  have hr' : quarticAt P r = 0 := by
    rw [← binary_affine]; exact h _ _ ((binary_affine Q r).trans hr)
  have he (u) : quarticAt (cubicChart Q r) u = 0 → quarticAt (cubicChart P r) u = 0 := by
    rw [← binary_affine,← binary_affine,(cubic_changes Q r).value,(cubic_changes P r).value]
    exact h _ _
  obtain ⟨s,hs,hc⟩ := cubic_proportional (cubic_top hr) (by rwa [cubic_den])
    (cubic_top hr') (by rwa [cubic_den]) he
  simpa only [cubic_j,cubic_mu] using scalar_invariants hs hc y (x-r*y)

theorem marked_invariant [IsAlgClosed M] (hq : jDen Q ≠ 0) (hp : jDen P ≠ 0)
    (hn : a*d-b*c ≠ 0)
    (h : ∀ u v, binaryQ Q (a*u+b*v) (c*u+d*v) = 0 → binaryQ P u v = 0) (x y : M) :
    jInvariant P = jInvariant Q ∧ binaryMu P x y = binaryMu Q (a*x+b*y) (c*x+d*y) := by
  obtain ⟨T,ht⟩ := changes_projective Q hn
  have hd : jDen T ≠ 0 := by rw [ht.den]; exact mul_ne_zero (pow_ne_zero _ hn) hq
  have he (u v) : binaryQ T u v = 0 → binaryQ P u v = 0 := by rw [ht.value]; exact h u v
  obtain ⟨hj,hm⟩ := same_branch hd hp he x y
  exact ⟨hj.trans (ht.j hn),hm.trans (ht.mu hn x y)⟩

theorem marked_affine [IsAlgClosed M] (hq : jDen Q ≠ 0) (hp : jDen P ≠ 0)
    (hn : a*d-b*c ≠ 0)
    (h : ∀ u v, binaryQ Q (a*u+b*v) (c*u+d*v) = 0 → binaryQ P u v = 0)
    (hx : c*x+d ≠ 0) : muInvariant P x = muInvariant Q ((a*x+b)/(c*x+d)) := by
  have he := (marked_invariant hq hp hn h x 1).2
  rwa [mu_affine,mul_one,mul_one,mu_to_affine Q hx] at he

end Septic.Diagram
