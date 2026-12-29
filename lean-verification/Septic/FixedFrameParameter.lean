import Septic.CoordinateField
import Septic.RightDefinition
import Septic.OrientedBase

/-! Записка 50. Последний вывод теоремы 1 для фиксированной проективной матрицы B. -/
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

theorem roots_stable (hx : RootLabels a b c x) (hk : coeffField k a b c ≤ D) :
    StableSet D x := by
  obtain ⟨a,b,c,hx⟩ := over_coeff hx hk
  intro σ
  obtain ⟨g,hg⟩ := perm_of_roots hx σ ⟨σ.commutes a,σ.commutes b,σ.commutes c⟩
  exact ⟨g,funext hg⟩

theorem StableSet.square (h : StableSet D x) : StableSet D (squared x) := by
  intro σ
  obtain ⟨g,hg⟩ := h σ
  refine ⟨g,funext fun i => ?_⟩
  change σ ((x i)^2) = (x (g i))^2
  rw [map_pow,show σ (x i) = x (g i) from congrFun hg i]

theorem StableSet.frame (h : StableSet D x) (he : GraphEq x y B.a B.b B.c B.e)
    (hf : coordinates K (entries B) ≤ D) : StableSet D y := by
  intro σ
  obtain ⟨g,hg⟩ := h σ
  obtain ⟨l,hl,ha,hb,hc,hd⟩ := entries_scale σ hf
  refine ⟨g,funext fun i => ?_⟩
  have hh := congrArg σ (he i)
  simp only [map_add,map_mul,ha,hb,hc,hd,show σ (x i) = x (g i) from congrFun hg i] at hh
  change σ (y i) = y (g i)
  apply mul_left_cancel₀ (mul_ne_zero hl (he.finite B.det (g i)))
  linear_combination hh - l*he (g i)

theorem fixed_frame_parameter [CharZero k] [CharZero M] [IsAlgClosed M]
    (hx : RootLabels a b c x) (hk : coeffField k a b c ≤ K)
    (he : GraphEq x y B.a B.b B.c B.e)
    (h : RightChoice k (squared y) t d r)
    (hi : Function.Injective (squared y)) (hr : 3 ≤ crossRank k (squared y)) :
    d ∈ coordinates K (entries B) := by
  have hs := roots_stable hx (hk.trans (base_coordinates K (entries B)))
  exact h.defined hi hr (hs.frame he (K := K) (B := B) le_rfl).square

end Septic.Descent
