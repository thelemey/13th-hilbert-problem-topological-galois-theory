import Septic.TraceRight
import Septic.QuarterFrame

/-! Записка 50. Левая матрица и правая стрелка из равенства следа в поле одного корня. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open Quarter IntermediateField
open scoped IntermediateField
variable {k M : Type} [Field k] [Field M]

variable {E A : Type} [Field E] [Field A] [Algebra k E] [Algebra E A] [Algebra E M]
    {x : Label → M} {w z : A}

theorem slot_frame (σ : Label ↪ (A →ₐ[E] M))
    (he : slots σ w = x) (hb : InvolutionForm k E w z) :
    ∃ (B : Frame E) (d : E) (y : Label → M),
      d ∉ Set.range (algebraMap k E) ∧ B.On x y ∧
        ∀ i, (1-algebraMap E M d*squared y i)*slots σ z i = 1-squared y i := by
  obtain ⟨a,b,c,e,d,hb,hd,hu,hv,hz⟩ := hb
  let j := algebraMap E A
  let u := fractional (j a) (j b) (j c) (j e) w
  have hc : (j c*w+j e)*u = j a*w+j b := mul_div_cancel₀ _ hu
  have hf : (1-j d*u^2)*z = 1-u^2 := by rw [hz];exact mul_div_cancel₀ _ hv
  have hx (i) : σ i w = x i := congrFun he i
  refine ⟨⟨a,b,c,e,hb⟩,d,slots σ u,hd,fun i => ?_,fun i => ?_⟩
  · simpa only [j,map_mul,map_add,AlgHom.commutes,hx,slots] using congrArg (σ i) hc
  · simpa only [squared,j,map_mul,map_sub,map_one,map_pow,AlgHom.commutes,slots]
      using congrArg (σ i) hf

variable [Algebra k M] [CharZero k] [IsAlgClosed k] [CharZero M] [CharZero E]
    [IsScalarTower k E M] [IsGalois E M]

theorem trace_frame (π : A7 ≃* (M ≃ₐ[E] M)) (hp : PermutesSeven π x)
    (hi : Function.Injective x) (ht : Algebra.trdeg k E = 3)
    {i : Label} (σ : Label ↪ (E⟮x i⟯ →ₐ[E] M))
    (he : slots σ (rootAt E (x i)) = x) {z h : E⟮x i⟯}
    (hb : InvolutionForm k E (rootAt E (x i)) z) (hz : z ≠ 0)
    (hj : Function.Injective (slots σ z)) (hr : crossRank k (slots σ z) = 3)
    (hh : h ∈ elementU k E z) (hn : h ≠ 0)
    (hI : 7*(h^2/z)-algebraMap E E⟮x i⟯ (Algebra.trace E E⟮x i⟯ (h^2/z)) = 0) :
    ∃ (B : Frame E) (d : E) (y : Label → M) (r : M),
      d ∉ Set.range (algebraMap k E) ∧ B.On x y ∧
      RightChoice k (squared y) (slots σ h) (algebraMap E M d) r ∧
      Function.Injective (squared y) ∧ 3 ≤ crossRank k (squared y) := by
  obtain ⟨B,d,y,hd,hB,hy⟩ := slot_frame σ he hb
  have hd' : algebraMap E M d ≠ 1 := by
    rw [← map_one (algebraMap E M)]
    exact (algebraMap E M).injective.ne (fun e => hd ⟨1,(map_one _).trans e.symm⟩)
  obtain ⟨r,hc⟩ := trace_right π hp hi ht σ he hz hj hr hh hn hI hd' hy
  exact ⟨B,d,y,r,hd,hB,hc⟩

end Septic.Descent
