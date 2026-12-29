import Septic.FrobeniusCoordinates
import Septic.FrobeniusUnity
import Septic.NinetyMonodromy
import Septic.FrobeniusPoints

/-! Записка 54. §§4–5. Модель над простым полем применима к каждой паре в поле вычетов. Непостоянство абсциссы. -/
namespace Septic.Frobenius
open Ninety
open scoped Classical
variable {R : Type} [Field R] [CharP R 17] {u v t w y z : R}
open IntermediateField
open scoped IntermediateField
variable {k : Type} [Field k] [Algebra k R] {K : IntermediateField k R}
variable {τ : A7 →* (R ≃ₐ[k] R)} {x : Label → R} {i j : Label} {s : R}
    (hi : Function.Injective x) (he : ∀ g i, τ g (x i) = x (g • i)) (hij : i ≠ j)

include hi he hij

omit [CharP R 17] in
theorem moving_sum : ∃ g, τ g (x i + x j) ≠ x i + x j := by
  obtain ⟨l,hl,hl'⟩ : ∃ l : Label, i ≠ l ∧ l ≠ j :=
    (show ∀ a b : Label, ∃ l : Label, a ≠ l ∧ l ≠ b by decide) i j
  obtain ⟨g,hg,hg'⟩ := SevenRelations.two i j i l hij hl
  refine ⟨g,fun h => hl' (hi (add_left_cancel (a:=x i) ?_))⟩
  rwa [map_add,he,he,hg,hg'] at h

omit [CharP R 17] in
theorem good_sum : x i + x j ≠ 0 ∧ x i + x j ≠ 1 ∧ x i + x j ≠ 3 := by
  obtain ⟨g,hg⟩ := moving_sum hi he hij
  exact ⟨fun h => hg (by rw [h,map_zero]),fun h => hg (by rw [h,map_one]),
    fun h => hg (by rw [h,map_ofNat])⟩

variable (hp : sevenPolynomial x = poly 14 s)
include hp

theorem pair_model :
    let t := coord (x i+x j) (x i*x j)
    let w := ordinate (x i) (x j)
    t ≠ 0 ∧ denom t ≠ 0 ∧ w ≠ 0 ∧ w^2 = cubic t ∧
      (model R).toAffine.Equation (7*t) (7*w) ∧
      unordered k (x i) (x j) = k⟮t⟯ ∧ ordered k (x i) (x j) = ordered k t w := by
  intro t w
  have hn := hi.ne hij
  have hh : sevenPolynomial x = poly (algebraMap k R 14) s := by rw [map_ofNat,hp]
  have hf := (Ninety.root hh i).trans (Ninety.root hh j).symm
  rw [map_ofNat] at hf
  obtain ⟨h₀,h₁,h₃⟩ := good_sum hi he hij
  obtain ⟨ht,hd,hw,hc,_⟩ := cubic_pair hn hf h₀ h₁ h₃
  exact ⟨ht,hd,hw,hc,(model_iff t w).mpr hc,unordered_rational k hn hf h₀ h₁ h₃,
    pair_field k hn hf h₀ h₁ h₃⟩

theorem moving_coord [IsAlgClosed k] :
    Transcendental k (coord (x i+x j) (x i*x j)) := by
  intro h
  obtain ⟨g,hg⟩ := moving_sum hi he hij
  obtain ⟨_,_,_,_,_,hu,_⟩ := pair_model hi he hij hp
  have hh : x i + x j ∈ unordered k (x i) (x j) := subset_adjoin k _ (by simp)
  rw [hu] at hh
  have ha := adjoin_simple_le_iff.mpr (mem_algebraicClosure_iff.mpr h)
  exact hg (fixes_algebraic _ (mem_algebraicClosure_iff.mp (ha hh)))

end Septic.Frobenius
