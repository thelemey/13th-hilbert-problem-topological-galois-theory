import Septic.PointedQuartic

/-! Записка 49, §4. Граф перехода от отмеченной квартики к кубике.
Уравнения графа позволяют проверять оба направления, не сокращая
старший коэффициент в прямом направлении. -/
namespace Septic.Diagram.Pointed
open WeierstrassCurve
variable {M : Type} [Field M] [CharZero M] {Q : Quartic M} {q x v u z : M}

def top (Q : Quartic M) (q x v : M) := 2*q*v + Q 1*x + 2*Q 0

def image (Q : Quartic M) (q x v : M) : M × M :=
  let u := top Q q x v / x^2
  (u,(lead Q u*x-middle Q u)/(2*q))

def preimage (Q : Quartic M) (q u z : M) : M × M :=
  let x := (2*q*z+middle Q u)/lead Q u
  (x,(u*x^2-Q 1*x-2*Q 0)/(2*q))

structure Graph (Q : Quartic M) (q x v u z : M) : Prop where
  fst : u*x^2-Q 1*x-2*Q 0 = 2*q*v
  snd : lead Q u*x-middle Q u = 2*q*z

omit [CharZero M] in
theorem Graph.quartic (g : Graph Q q x v u z) (hq : q^2 = Q 0) :
    4*Q 0*(v^2-quarticAt Q x) = x^2 * relation Q x u := by
  rw [← quartic_identity,g.fst,mul_pow,mul_pow,hq]
  ring

omit [CharZero M] in
theorem Graph.cubic (g : Graph Q q x v u z) (hq : q^2 = Q 0) :
    4*Q 0*(z^2-(u^3+(pointed Q).a₂*u^2+(pointed Q).a₄*u+(pointed Q).a₆)) =
      lead Q u * relation Q x u := by
  rw [← cubic_identity,g.snd,mul_pow,mul_pow,hq]
  ring

omit [CharZero M] in
theorem Graph.zero (g : Graph Q q x v u z) (hq : q^2 = Q 0)
    (hx : x ≠ 0) (hv : v^2 = quarticAt Q x) : relation Q x u = 0 := by
  have he := g.quartic hq
  rw [hv,sub_self,mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hx)

theorem Graph.forward (g : Graph Q q x v u z) (hq : q^2 = Q 0) (hn : q ≠ 0)
    (hx : x ≠ 0) (hv : v^2 = quarticAt Q x) :
    (pointed Q).toAffine.Equation u z := by
  have he := g.cubic hq
  rw [g.zero hq hx hv,mul_zero] at he
  have h4 : 4*Q 0 ≠ 0 := mul_ne_zero (by norm_num) (hq ▸ pow_ne_zero 2 hn)
  rw [Affine.equation_iff]
  simpa [pointed,toAffine] using sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h4)

theorem Graph.backward (g : Graph Q q x v u z) (hq : q^2 = Q 0) (hn : q ≠ 0)
    (hl : lead Q u ≠ 0) (he : (pointed Q).toAffine.Equation u z) :
    v^2 = quarticAt Q x := by
  have hs : z^2 = u^3+(pointed Q).a₂*u^2+(pointed Q).a₄*u+(pointed Q).a₆ := by
    simpa [Affine.equation_iff,pointed,toAffine] using he
  have hc := g.cubic hq
  rw [hs,sub_self,mul_zero] at hc
  have h := g.quartic hq
  rw [(mul_eq_zero.mp hc.symm).resolve_left hl,mul_zero] at h
  have h4 : 4*Q 0 ≠ 0 := mul_ne_zero (by norm_num) (hq ▸ pow_ne_zero 2 hn)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h4)

theorem graph_image (Q : Quartic M) (hn : q ≠ 0) (hx : x ≠ 0) (v : M) :
    Graph Q q x v (image Q q x v).1 (image Q q x v).2 := by
  have h₂ : 2*q ≠ 0 := mul_ne_zero (by norm_num) hn
  constructor <;> dsimp only [image]
  · rw [div_mul_cancel₀ _ (pow_ne_zero _ hx),top]
    ring
  · rw [mul_div_cancel₀ _ h₂]

theorem graph_preimage (hn : q ≠ 0) (hl : lead Q u ≠ 0) (z : M) :
    Graph Q q (preimage Q q u z).1 (preimage Q q u z).2 u z := by
  have h₂ : 2*q ≠ 0 := mul_ne_zero (by norm_num) hn
  constructor <;> dsimp only [preimage]
  · rw [mul_div_cancel₀ _ h₂]
  · rw [mul_div_cancel₀ _ hl,add_sub_cancel_right]

theorem Graph.image_eq (g : Graph Q q x v u z) (hn : q ≠ 0) (hx : x ≠ 0) :
    image Q q x v = (u,z) := by
  have hu : top Q q x v / x^2 = u := by
    rw [div_eq_iff (pow_ne_zero _ hx),top,← g.fst]
    ring
  dsimp only [image]
  rw [hu,g.snd,mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hn)]

theorem Graph.preimage_eq (g : Graph Q q x v u z) (hn : q ≠ 0) (hl : lead Q u ≠ 0) :
    preimage Q q u z = (x,v) := by
  dsimp only [preimage]
  rw [← g.snd,sub_add_cancel,mul_div_cancel_left₀ _ hl,g.fst,
    mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hn)]

end Septic.Diagram.Pointed
