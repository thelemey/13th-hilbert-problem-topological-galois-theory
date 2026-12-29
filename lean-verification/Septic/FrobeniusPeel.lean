import Septic.FrobeniusDegree
import Septic.FrobeniusTest

/-! Записка 54. §5. Снятие общей степени Фробениуса со всей семёрки по индукции по степени отображения. -/
namespace Septic.Frobenius
open Polynomial IntermediateField Module Descent
open scoped Classical IntermediateField WithZero
variable {k R : Type} [Field k] [Field R] [CharP R 17] [Algebra k R]
    {x y : R} {A : IntermediateField k R}
variable [IsAlgClosed k] {τ : A7 →* (R ≃ₐ[k] R)} {z : Label → R} {s : R}
    (hi : Function.Injective z) (he : ∀ g i, τ g (z i) = z (g • i))

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

include hi he
omit [CharP R 17] in
theorem moving_zero : Transcendental k (z 0) := by
  intro ha
  obtain ⟨g,hg⟩ := moveLabel 0 1
  have hh := fixes_algebraic (τ g) ha
  rw [he,hg] at hh
  exact (by decide : (1:Label) ≠ 0) (hi hh)

variable (hp : sevenPolynomial z = Ninety.poly 14 s)
include hp
omit [IsAlgClosed k] in
theorem peel_step {u : Label → R} (hu : ∀ i, u i ^ 17 = z i) :
    Function.Injective u ∧ (∀ g i, τ g (u i) = u (g • i)) ∧
      ∃ t, t^17 = s ∧ sevenPolynomial u = Ninety.poly 14 t := by
  have hin : Function.Injective u := by
    intro i j h
    apply hi
    rw [← hu,← hu,h]
  have hev (g i) : τ g (u i) = u (g • i) := by
    apply power_inj
    change τ g (u i) ^ 17 = u (g • i) ^ 17
    rw [← map_pow,hu,hu,he]
  have hf (i) : Ninety.f 14 (u i) ^ 17 = s := by
    have hh : sevenPolynomial z = Ninety.poly (algebraMap k R 14) s := by rw [map_ofNat,hp]
    have ht := Ninety.root hh i
    rw [map_ofNat] at ht
    change frobenius R 17 (Ninety.f 14 (u i)) = s
    have hm : frobenius R 17 (u i) = z i := hu i
    simpa only [Ninety.f,map_mul,map_sub,map_one,map_ofNat,map_pow,hm] using ht
  exact ⟨hin,hev,_,hf 0,Ninety.factor hin fun i => power_inj ((hf i).trans (hf 0).symm)⟩

theorem peel (h : CurveField k R) :
    ∃ (n : ℕ) (u : Label → R) (t : R), (∀ i, u i ^ (17^n) = z i) ∧ t ^ (17^n) = s ∧
      Function.Injective u ∧ (∀ g i, τ g (u i) = u (g • i)) ∧
      sevenPolynomial u = Ninety.poly 14 t ∧ (∀ i (a : R), a^17 ≠ u i) := by
  generalize hd : finrank k⟮z 0⟯ R = m
  induction m using Nat.strong_induction_on generalizing z s with
  | h m ih =>
    by_cases hn : ∀ i (a : R), a^17 ≠ z i
    · exact ⟨0,z,s,fun i => by simp,by simp,hi,he,hp,hn⟩
    push Not at hn
    obtain ⟨i,a,ha⟩ := hn
    have hu (j : Label) : ∃ b : R, b^17 = z j := by
      obtain ⟨g,hg⟩ := moveLabel i j
      exact ⟨τ g a,by rw [← map_pow,ha,he,hg]⟩
    choose u hu using hu
    obtain ⟨hi',he',t,ht,hp'⟩ := peel_step hi he hp hu
    have hx := moving_zero hi' he'
    letI := finite_parameter h.fg h.trdeg hx
    have hl : finrank k⟮u 0⟯ R < m := by
      rw [← hd,← hu,power_tower hx]
      have hpos : 0 < finrank k⟮u 0⟯ R := finrank_pos
      omega
    obtain ⟨n,w,r,hw,hr,hrest⟩ := ih _ hl hi' he' hp' rfl
    refine ⟨n+1,w,r,fun j => ?_,?_,hrest⟩
    · rw [pow_succ,pow_mul,hw,hu]
    · rw [pow_succ,pow_mul,hr,ht]

end Septic.Frobenius
