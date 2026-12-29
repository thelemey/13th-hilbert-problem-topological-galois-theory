import Septic.HasseDiagonalAction
import Septic.HasseCharacter

/-! Записка 55. §3. Пятнадцать треугольных тестов разделяют векторы обеих внешних степеней. -/
namespace Septic.HasseWitt
open Finset Frobenius Equiv Module
open scoped Classical
variable {k : Type} [Field k] {four : Bool}

namespace Wedges

theorem map_family {E D ι : Type} [AddCommGroup E] [AddCommGroup D] [Module k E]
    [Module k D] [Fintype ι] (T : E ≃ₗ[k] D) (u : ι → E) (c : ι → k) :
    T (∑ i, c i • u i) = ∑ i, c i • T (u i) := by
  simp only [map_sum,map_smul]

variable [CharP k 17]

theorem star_span (W : Skew k) :
    ∑ p, (triangles k W) p • star k p = W := by
  apply (triangles k).injective
  have he (p : Pair) : triangles k (star k p) = Pi.single p 1 := restrict_star k p
  rw [map_family (E:=Skew k) (D:=Pair → k) (k:=k) (ι:=Pair) (triangles k) (star k) (triangles k W)]
  funext i
  simp [he,Finset.sum_apply,Pi.single_apply]

noncomputable def detect (k : Type) [Field k] (four : Bool) (p : Pair) :=
  dualize k four (star k p)

theorem dual_star_span (F : Dual k (Exterior k four)) :
    ∃ c : Pair → k, F = ∑ p, c p • detect k four p := by
  obtain ⟨W,rfl⟩ := (duality k four).surjective F
  refine ⟨triangles k W,?_⟩
  have he (p : Pair) : duality k four (star k p) = detect k four p := rfl
  conv_lhs => rw [← star_span W]
  rw [map_family (E:=Skew k) (D:=Dual k (Exterior k four)) (k:=k) (ι:=Pair)
    (duality k four) (star k) (triangles k W)]
  simp only [he]

theorem detect_ext {x y : Exterior k four}
    (h : ∀ p, detect k four p x = detect k four p y) : x = y := by
  apply (bidual k four).injective
  apply LinearMap.ext
  intro F
  change F x = F y
  obtain ⟨c,hc⟩ := dual_star_span F
  rw [hc]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,h]

theorem hodge_detect (x : Exterior k true) (p : Pair) :
    detect k false p (hodge k x) = detect k true p x := by
  rw [hodge_apply]
  have he : twist k (detect k false p) = detect k true p :=
    congrArg (duality k true) ((duality k false).symm_apply_apply (star k p))
  rw [he]


end Wedges

end Septic.HasseWitt
