import Septic.PointedGraph
import Septic.CurveTwist

/-! Записка 49, §7. Отмеченный инвариант выражается через
абсциссу второго прообраза нуля и инварианты Вейерштрасса. -/
namespace Septic.Diagram.Pointed
open WeierstrassCurve
variable {M : Type} [Field M] [CharZero M] {Q : Quartic M} {q : M}

def mateX (Q : Quartic M) := Q 1^2 / (4*Q 0) - Q 2

def mateY (Q : Quartic M) (q : M) := -middle Q (mateX Q) / (2*q)

def markedInvariant (W : WeierstrassCurve M) (u : M) := 16*(12*u+W.b₂)^2/W.c₄

theorem mate_relation (h : Q 0 ≠ 0) : relation Q 0 (mateX Q) = 0 := by
  rw [relation,mateX,sub_add_cancel,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h)]
  ring

theorem mate_graph (Q : Quartic M) (hq : q^2 = Q 0) (hn : q ≠ 0) :
    Graph Q q 0 (-q) (mateX Q) (mateY Q q) := by
  constructor
  · rw [← hq]
    ring
  · rw [mateY,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hn),mul_zero,zero_sub]

theorem mate_point (hq : q^2 = Q 0) (hn : q ≠ 0) :
    (pointed Q).toAffine.Equation (mateX Q) (mateY Q q) := by
  have hh : Q 0 ≠ 0 := hq ▸ pow_ne_zero 2 hn
  have he := (mate_graph Q hq hn).cubic hq
  rw [mate_relation hh,mul_zero] at he
  rw [Affine.equation_iff]
  simpa [pointed,toAffine] using sub_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hh))

theorem mu_pointed (h : Q 0 ≠ 0) (hi : invariantI Q ≠ 0) :
    muInvariant Q 0 = markedInvariant (pointed Q) (mateX Q) := by
  rw [markedInvariant,pointed_c4]
  simp [muInvariant,muDen,quarticHessian,quarticAt,quarticD,quarticDD,mateX,b₂,pointed]
  field_simp
  ring

theorem mu_shift (P : Quartic M) (r : M) (h : muDen P r ≠ 0) :
    muInvariant P r = markedInvariant (pointed (shiftQ P r)) (mateX (shiftQ P r)) := by
  have hi := left_ne_zero_of_mul h
  have hn : quarticAt P r ≠ 0 := fun hh => h (by simp [muDen,hh])
  rw [← mu_pointed (show shiftQ P r 0 ≠ 0 from hn) (by rwa [shift_I])]
  have hv : quarticAt (shiftQ P r) 0 = quarticAt P r := by rw [shift_eval,add_zero]
  have hd : quarticD (shiftQ P r) 0 = quarticD P r := by simp [quarticD,shiftQ]
  have hs : quarticDD (shiftQ P r) 0 = quarticDD P r := by
    simp [quarticDD,shiftQ]
    ring
  unfold muInvariant muDen quarticHessian
  rw [shift_I,hv,hd,hs]

omit [CharZero M] in
theorem marked_change (W : WeierstrassCurve M) (C : VariableChange M) (x : M) :
    markedInvariant (C • W) ((x-C.r)/(C.u:M)^2) = markedInvariant W x := by
  rw [markedInvariant,markedInvariant,variableChange_b₂,variableChange_c₄]
  have hu := C.u.ne_zero
  have he : 12*((x-C.r)/(C.u:M)^2)+(↑(C.u⁻¹):M)^2*(W.b₂+12*C.r) =
      (↑(C.u⁻¹):M)^2*(12*x+W.b₂) := by
    rw [Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [he,mul_pow,← pow_mul]
  have hh : (↑(C.u⁻¹):M)^4 ≠ 0 := pow_ne_zero _ (C.u⁻¹).ne_zero
  rw [show 2*2 = (4:ℕ) by decide,← mul_assoc,mul_comm (16:M),mul_assoc,
    mul_div_mul_left _ _ hh]

end Septic.Diagram.Pointed
