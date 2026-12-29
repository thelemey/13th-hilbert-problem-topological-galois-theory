import Septic.PointedGraph

/-! Записка 49, §4. Вторая карта восстанавливает первую координату
даже там, где квадратное уравнение для неё становится линейным.
Одновременное вырождение обеих карт дало бы особую точку кубики. -/
namespace Septic.Diagram.Pointed
open WeierstrassCurve
variable {M : Type} [Field M] [CharZero M] {Q : Quartic M} {q x v u z : M}

def lastCoeff (Q : Quartic M) (u : M) := Q 1^2 - 4*Q 0*(u+Q 2)

open scoped Classical in
noncomputable def recover (Q : Quartic M) (q u z : M) : M × M :=
  let x := if lead Q u = 0 then lastCoeff Q u/(2*middle Q u)
    else (2*q*z+middle Q u)/lead Q u
  (x,(u*x^2-Q 1*x-2*Q 0)/(2*q))

omit [CharZero M] in
theorem derivative (Q : Quartic M) (u : M) :
    4*Q 0*(3*u^2+2*(pointed Q).a₂*u+(pointed Q).a₄) =
    2*Q 1*middle Q u - 2*u*lastCoeff Q u + 4*Q 0*lead Q u := by
  simp only [pointed,lead,middle,lastCoeff]
  ring

theorem Graph.middle_ne [(pointed Q).IsElliptic] (g : Graph Q q x v u z)
    (hq : q^2 = Q 0) (hn : q ≠ 0) (hx : x ≠ 0) (hv : v^2 = quarticAt Q x)
    (hl : lead Q u = 0) : middle Q u ≠ 0 := by
  intro hm
  have h₂ : 2*q ≠ 0 := mul_ne_zero (by norm_num) hn
  have h4 : 4*Q 0 ≠ 0 := mul_ne_zero (by norm_num) (hq ▸ pow_ne_zero 2 hn)
  have hz : z = 0 := (mul_eq_zero.mp (show 2*q*z = 0 by rw [← g.snd,hl,hm]; ring)).resolve_left h₂
  have hc : lastCoeff Q u = 0 := by
    simpa [relation,lastCoeff,hl,hm] using g.zero hq hx hv
  have hd := derivative Q u
  rw [hl,hm,hc,mul_zero,mul_zero,mul_zero,sub_zero,add_zero] at hd
  have hd' := (mul_eq_zero.mp hd).resolve_left h4
  have hs := (Affine.nonsingular_iff _ _).mp
    ((Affine.equation_iff_nonsingular (W := pointed Q)).mp (g.forward hq hn hx hv))
  rcases hs.2 with he | he
  · exact he (by simp [toAffine,hd',hz])
  · exact he (by simp [toAffine,pointed,hz])

theorem Graph.recover_eq [(pointed Q).IsElliptic] (g : Graph Q q x v u z)
    (hq : q^2 = Q 0) (hn : q ≠ 0) (hx : x ≠ 0) (hv : v^2 = quarticAt Q x) :
    recover Q q u z = (x,v) := by
  by_cases hl : lead Q u = 0
  · have hm := g.middle_ne hq hn hx hv hl
    have hc : lastCoeff Q u / (2*middle Q u) = x := by
      rw [div_eq_iff (mul_ne_zero (by norm_num) hm)]
      have he := g.zero hq hx hv
      rw [relation,hl] at he
      unfold lastCoeff
      linear_combination he
    dsimp only [recover]
    rw [if_pos hl,hc,g.fst,mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hn)]
  · simpa only [recover,if_neg hl,preimage] using g.preimage_eq hn hl

theorem image_injective [(pointed Q).IsElliptic] (hq : q^2 = Q 0) (hn : q ≠ 0) :
    Set.InjOn (fun a : M × M => image Q q a.1 a.2)
      {a | a.1 ≠ 0 ∧ a.2^2 = quarticAt Q a.1} := by
  have h : Set.LeftInvOn (fun b : M × M => recover Q q b.1 b.2)
      (fun a : M × M => image Q q a.1 a.2) {a | a.1 ≠ 0 ∧ a.2^2 = quarticAt Q a.1} :=
    fun a ha => (graph_image Q hn ha.1 a.2).recover_eq hq hn ha.1 ha.2
  exact h.injOn

end Septic.Diagram.Pointed
