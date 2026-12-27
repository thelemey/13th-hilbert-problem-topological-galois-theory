import Septic.OrbitTransfer
import Septic.OneSquare
import Septic.ThetaTower

/-! Записка 41, §9. Действие стрелок в семилистном поле.
Конечное значение одной ветви определяет всю семёрку. -/
namespace Septic
open IntermediateField

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {E : IntermediateField k Ω} {M : IntermediateField E Ω}
    {π : A7 ≃* (M ≃ₐ[E] M)} {y : Label → M} {z : Ω}

theorem fractional_injective {P : Type} [Field P] {x : Label → P} {a b c d : P}
    (hi : Function.Injective x) (hd : a*d-b*c ≠ 0) (hn : ∀ j, c*x j+d ≠ 0) :
    Function.Injective (fractional a b c d ∘ x) := by
  intro i j he
  have hh := fractional_difference (A := a) (B := b) (hn i) (hn j)
  change fractional a b c d (x i) = fractional a b c d (x j) at he
  rw [he,sub_self,mul_zero] at hh
  exact hi (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hd))

theorem mobius_orbit (hy : PermutesSeven π y) (hi : Function.Injective y)
    (h : Mobius E (y 0 : Ω) z) :
    ∃ w : Label → M, PermutesSeven π w ∧ Function.Injective w ∧ (w 0 : Ω) = z ∧
      theta k w = theta k y := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,hn,h₀,rfl⟩ := h
  let A := algebraMap E M (⟨a,ha⟩ : E)
  let B := algebraMap E M (⟨b,hb⟩ : E)
  let C := algebraMap E M (⟨c,hc⟩ : E)
  let D := algebraMap E M (⟨d,hd⟩ : E)
  have he : A*D-B*C ≠ 0 := fun h => hn (congrArg M.val h)
  have hp : C*y 0+D ≠ 0 := fun h => h₀ (congrArg M.val h)
  have hq (j : Label) : C*y j+D ≠ 0 := by
    obtain ⟨g,hg⟩ := moveLabel j 0
    intro hz
    have hh := congrArg (π g) hz
    unfold C D at hh
    rw [map_add,map_mul,AlgEquiv.commutes,AlgEquiv.commutes,hy,hg,map_zero] at hh
    exact hp hh
  refine ⟨fractional A B C D ∘ y,?_,fractional_injective hi he hq,rfl,
    theta_fractional k he hq⟩
  intro g j
  simp only [Function.comp_apply,A,B,C,D,fractional,map_div₀,map_add,map_mul,
    AlgEquiv.commutes,hy g j]

theorem one_square_orbit (hy : PermutesSeven π y) (hi : Function.Injective y)
    (hs : ∀ v, PermutesSeven π v → Function.Injective v →
      (theta k v = 0 ↔ theta k (fun j => v j ^ 2) = 0))
    (h : OneSquare E (y 0 : Ω) z) :
    ∃ w : Label → M, PermutesSeven π w ∧ Function.Injective w ∧ (w 0 : Ω) = z ∧
      (theta k w = 0 ↔ theta k y = 0) := by
  rcases h with hf | ⟨t,ht,hu⟩
  · obtain ⟨w,hw,hj,he,hθ⟩ := mobius_orbit hy hi hf
    exact ⟨w,hw,hj,he,by rw [hθ]⟩
  obtain ⟨v,hv,hj,he,hθ⟩ := mobius_orbit hy hi ht
  have hr : Realizes E v := fun g => ⟨π g,hv g⟩
  rw [← he] at hu
  obtain ⟨w,hw,hl,hz,hh⟩ := mobius_orbit (PermutesSeven.square π hv)
    (square_injective hr hj) hu
  exact ⟨w,hw,hl,hz,by rw [hh,← hs v hv hj,hθ]⟩

end Septic
