import Septic.SignCondition

/-! Записка 48. Спуск семи значений одной дроби в поле
одного корня. Достаточно проверить знаменатели в общем надполе. -/
namespace Septic
variable {k E A Ω : Type} [Field k] [Field E] [Field A] [Field Ω]
    [Algebra k E] [Algebra E A] [Algebra E Ω]

def InvolutionValues (k E : Type) [Field k] [Field E] [Algebra k E] [Algebra E Ω]
    (x z : Label → Ω) : Prop :=
  ∃ a b c e d : E, a*e-b*c ≠ 0 ∧ d ∉ Set.range (algebraMap k E) ∧
    ∀ i, let j := algebraMap E Ω
         let y := fractional (j a) (j b) (j c) (j e) (x i)
         j c*x i+j e ≠ 0 ∧ 1-j d*y^2 ≠ 0 ∧ (1-y^2)/(1-j d*y^2) = z i

theorem InvolutionValues.lift {x v : Label → Ω} (h : InvolutionValues k E x v)
    (σ : Label ↪ (A →ₐ[E] Ω)) {w : A} (hw : slots σ w = x) :
    ∃ z : A, InvolutionForm k E w z ∧ slots σ z = v := by
  obtain ⟨a,b,c,e,d,hd,hn,hh⟩ := h
  let j := algebraMap E A
  let B := fractional (j a) (j b) (j c) (j e) w
  let l := algebraMap E Ω
  let Y := fractional (l a) (l b) (l c) (l e) ∘ x
  have he (i) : σ i w = x i := congrFun hw i
  have hy (i) : σ i B = Y i := by
    simp [Y,B,j,l,fractional,he]
  refine ⟨(1-B^2)/(1-j d*B^2),⟨a,b,c,e,d,hd,hn,?_,?_,rfl⟩,funext fun i => ?_⟩
  · intro hz
    apply (hh 0).1
    simpa [he] using congrArg (σ 0) hz
  · change 1-j d*B^2 ≠ 0
    intro hz
    apply (hh 0).2.1
    simpa only [j,map_zero,map_sub,map_one,map_mul,map_pow,AlgHom.commutes,hy] using congrArg (σ 0) hz
  · rw [slots,map_div₀,map_sub,map_one,map_pow,hy,map_sub,map_one,map_mul,map_pow,hy]
    unfold j
    rw [AlgHom.commutes]
    exact (hh i).2.2

end Septic
