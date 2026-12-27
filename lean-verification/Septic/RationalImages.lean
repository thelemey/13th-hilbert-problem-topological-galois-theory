import Septic.CommonRatio
import Mathlib.Tactic.ComputeDegree

/-! Записка 41, лемма 5. Явные числитель и знаменатель.
Неконстантность проверяется запретом P = aQ для любого a из базы. -/
namespace Septic
open Polynomial IntermediateField

variable {E M : Type} [Field E] [Field M] [Algebra E M] {x y z : M}

def RationalImage (E : Type) [Field E] [Algebra E M] (x z : M) : Prop :=
  ∃ P Q : E[X], P.natDegree ≤ 2 ∧ Q.natDegree ≤ 2 ∧
    (∀ a : E, P ≠ C a * Q) ∧ aeval x Q ≠ 0 ∧ z = aeval x P / aeval x Q

theorem eval_quad {w : M} (h : w ∈ quadPlane E x) :
    ∃ P : E[X], P.natDegree ≤ 2 ∧ aeval x P = w := by
  obtain ⟨a,b,c,he⟩ := (mem_three_span E _ _ _ _).mp h
  refine ⟨C a + C b * X + C c * X^2,by compute_degree!,?_⟩
  simp [he]

theorem rational_image (hz : z ∉ (⊥ : IntermediateField E M)) (hr : RatioIn (quadPlane E x) z) :
    RationalImage E x z := by
  obtain ⟨q,hq,hn,hp⟩ := hr
  obtain ⟨P,hd,he⟩ := eval_quad hp
  obtain ⟨Q,hf,hg⟩ := eval_quad hq
  refine ⟨P,Q,hd,hf,?_,by rwa [hg],by rw [he,hg,mul_div_cancel_left₀ _ hn]⟩
  intro a ha
  apply hz
  apply mem_bot.mpr
  refine ⟨a,?_⟩
  rw [ha,map_mul,aeval_C,hg,mul_comm (algebraMap E M a)] at he
  exact mul_left_cancel₀ hn he

theorem CommonRatio.images (h : CommonRatio E x y) :
    ∃ z, z ∉ (⊥ : IntermediateField E M) ∧ RationalImage E x z ∧ RationalImage E y z := by
  obtain ⟨w,hw,hx,hy⟩ := h
  exact ⟨w,hw,rational_image hw hx,rational_image hw hy⟩

end Septic
