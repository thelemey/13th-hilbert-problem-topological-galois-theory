import Septic.ProjectivePair
import Septic.OrbitArrow

/-! Записка 44, §4. В поле двойных отношений выбираем одну аффинную
карту, в которой все семь координат конечны. -/
namespace Septic
open IntermediateField
variable {M : Type} [Field M] {t x : Label → M}

theorem ProjectivePair.injective (h : ProjectivePair t x) (hi : Function.Injective t) :
    Function.Injective x := by
  obtain ⟨a,b,c,d,hd,h⟩ := h
  have he : fractional a b c d ∘ t = x := by
    funext i
    exact (div_eq_iff (h.finite hd i)).mpr ((h i).symm.trans (mul_comm _ _))
  rw [← he]
  exact fractional_injective hi hd (h.finite hd)

theorem ProjectivePair.normalized_eq (h : ProjectivePair t x) :
    normalized x = normalized t := by
  obtain ⟨a,b,c,d,hd,h⟩ := h
  have he : fractional a b c d ∘ t = x := by
    funext i
    exact (div_eq_iff (h.finite hd i)).mpr ((h i).symm.trans (mul_comm _ _))
  rw [← he]
  exact funext fun i => cross_fractional hd (h.finite hd) i 0 1 2

theorem finite_frame (k : Type) [Field k] [CharZero k] [Algebra k M] (hi : Function.Injective t) :
    ∃ u : Label → crossField k t, Function.Injective u ∧
      ProjectivePair t (algebraMap (crossField k t) M ∘ u) := by
  let D := crossField k t
  let z (i : Label) : D := ⟨normalized t i,subset_adjoin k _ (Set.mem_range_self i)⟩
  letI : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  letI : Infinite D := Infinite.of_injective _ (algebraMap k D).injective
  obtain ⟨a,ha⟩ := (Set.finite_range z).exists_notMem
  let u : Label → D := fun i => if i = 2 then 0 else (z i-a)⁻¹
  let A := t 1-t 0
  let B := t 1-t 2
  have h : ProjectivePair t (algebraMap D M ∘ u) := by
    refine ⟨A,-A*t 2,B-a.val*A,-B*t 0+a.val*A*t 2,?_,fun i => ?_⟩
    · have h₁ : A ≠ 0 := sub_ne_zero.mpr (hi.ne (by decide))
      have h₂ : B ≠ 0 := sub_ne_zero.mpr (hi.ne (by decide))
      have h₃ : t 2-t 0 ≠ 0 := sub_ne_zero.mpr (hi.ne (by decide))
      convert mul_ne_zero (mul_ne_zero h₁ h₂) h₃ using 1
      ring
    by_cases hz : i = 2
    · simp [hz,u]
    have hn : normalized t i-a.val ≠ 0 :=
      sub_ne_zero.mpr (fun he => ha ⟨i,Subtype.ext he⟩)
    have hw := weight_p hi i
    rw [pointP,if_neg hz,weight,if_neg hz] at hw
    change _ * algebraMap D M (u i) = _
    rw [show u i = (z i-a)⁻¹ from if_neg hz,map_inv₀,map_sub]
    change _ * (normalized t i-a.val)⁻¹ = _
    rw [← div_eq_mul_inv,div_eq_iff hn]
    unfold A B
    linear_combination -hw
  exact ⟨u,fun _ _ he => h.injective hi (congrArg (algebraMap D M) he),h⟩

end Septic
