import Septic.MarkedRows
import Septic.CriticalFieldEq
import Septic.RightScale

/-! Записка 50. Два возможных значения квадрата отношения строк над полем маркировки. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
variable {M : Type} [Field M] {t u : Label → M} {s : Finset Label} {i : Label}
variable {k : Type} [Field k] [Algebra k M] {z w : Label → M} {D : IntermediateField k M}
open IntermediateField
open scoped IntermediateField
variable {a b c d e p q r v : M}
open Quarter
variable {K E : IntermediateField k M} {B G : Frame M} {x y : Label → M}

theorem scale_conjugates [CharZero k] [CharZero M] [IsAlgClosed M] {i : Fin 3}
    (hj : coordinates K (branchQuad B) ≤ D) (hi : branchQuad B i ≠ 0)
    (hm : marking B i ∈ D) (hs : StableSet D x) (hb : GraphEq x y B.a B.b B.c B.e)
    (h : RightChoice k (squared y) t d r)
    (hy : Function.Injective (squared y)) (hr : 3 ≤ crossRank k (squared y))
    (σ : M ≃ₐ[D] M) :
    σ (rowRatio B ^ 2) = rowRatio B ^ 2 ∨ σ (rowRatio B ^ 2) = d*rowRatio B ^ 2 := by
  obtain ⟨p,q,hg⟩ := marked_rows σ hj hi hm
  obtain ⟨f,hf⟩ := hs σ
  have hh : GraphEq (x ∘ f) (y ∘ f) B.a B.b B.c B.e := fun j => hb (f j)
  have hc := conjugate_graph (B := B) σ hb
  rw [hf] at hc
  have hw (j) : (σ ∘ squared y) j = (p/q)^2*(squared y ∘ f) j := by
    rw [squared_map]
    change ((σ ∘ y) j)^2 = (p/q)^2*((y ∘ f) j)^2
    rw [hg.graph hh hc,mul_pow]
  have hσ : RightChoice k (σ ∘ squared y) (σ ∘ t) (σ d) (σ r) :=
    h.map (σ.restrictScalars k).toAlgHom
  have he : crossRank k (squared y ∘ f) = crossRank k (squared y) := by
    unfold crossRank
    rw [permuted_cross k hy]
  have he' := two_scales (h.permute hy f) hσ (hy.comp f.injective) (hr.trans_eq he.symm)
    (pow_ne_zero _ (div_ne_zero hg.1 hg.2.1)) hw
  rw [map_pow,← conjugate_ratio,hg.ratio,mul_pow]
  rcases he' with he'|he' <;> simp [he']

end Septic.Descent
