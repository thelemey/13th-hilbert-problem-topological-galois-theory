import Septic.SlopeProjection
import Septic.SevenRelations
import Septic.PolynomialCriterion

/-! Записка 49, §6. Для одной орбиты из семи различных точек
абсцисса не может совпасть ни с рациональным центром проекции,
ни с абсциссой одной из четырёх точек касания. -/
namespace Septic.Cubic
open WeierstrassCurve Affine Quarter Polynomial IntermediateField
open scoped Classical
variable {k M : Type} [Field k] [Field M] [Algebra k M] {B : IntermediateField k M}
    {W : WeierstrassCurve M} {X Y z r : Label → M} {d s : M}

structure Orbit (B : IntermediateField k M) (X : Label → M) : Prop where
  inj : Function.Injective X
  move : ∀ i j, ∃ σ : M ≃ₐ[B] M, σ (X i) = X j

theorem orbit_of_points (hp : ∀ i, W.toAffine.Nonsingular (X i) (Y i))
    (hi : Function.Injective (fun i => (X i,Y i)))
    (hs : ∀ g : A7, ∃ σ : M ≃ₐ[B] M, ∀ i, σ (X i) = X (g • i)) :
    Orbit B X := by
  refine ⟨?_,fun i j => ?_⟩
  · intro i j he
    by_contra hn
    have hu (a b : Label) (hab : a ≠ b) : X a = X b := by
      obtain ⟨g,hg,hg'⟩ := SevenRelations.two i j a b hn hab
      obtain ⟨σ,hσ⟩ := hs g
      rw [← hg,← hg',← hσ,← hσ,he]
    let P (m) := Point.some (hp m)
    have hv : Function.Injective P := by
      intro a b hh
      rw [show P a = Point.some (hp a) from rfl,show P b = Point.some (hp b) from rfl,
        Point.some.injEq] at hh
      exact hi (Prod.ext hh.1 hh.2)
    have ha (m : Label) (h : m ≠ 0) : P m = -P 0 :=
      ((axis_fiber (P m) (P 0)).mp (congrArg Option.some (hu m 0 h))).resolve_left (hv.ne h)
    exact hv.ne (show (1 : Label) ≠ 2 by decide)
      ((ha 1 (by decide)).trans (ha 2 (by decide)).symm)
  · obtain ⟨g,rfl⟩ := moveLabel i j
    obtain ⟨σ,hσ⟩ := hs g
    exact ⟨σ,hσ i⟩

theorem Orbit.outside (ho : Orbit B X) (i : Label) : X i ∉ B := by
  intro hi
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨σ,hσ⟩ := ho.move i j
  exact hj (ho.inj (hσ.symm.trans (σ.commutes (⟨_,hi⟩ : B))))

theorem Orbit.avoids (ho : Orbit B X) (hd : d ∈ B) (h₂ : W.a₂ ∈ B)
    (h₄ : W.a₄ ∈ B) (h₆ : W.a₆ ∈ B) (i : Label) : (halves W d).eval (X i) ≠ 0 := by
  intro he
  have hh (j : Label) : (halves W d).eval (X j) = 0 := by
    obtain ⟨σ,hσ⟩ := ho.move i j
    have hf (a) (ha : a ∈ B) : σ a = a := σ.commutes (⟨_,ha⟩ : B)
    rw [eval_halves] at he ⊢
    simpa only [gradient,cubicRhs,map_sub,map_mul,map_add,map_ofNat,map_pow,map_zero,
      hf _ hd,hf _ h₂,hf _ h₄,hf _ h₆,hσ] using congrArg σ he
  have hz := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ho.inj hh
    (by rw [degree_halves]; decide)
  have he' := degree_halves W d
  rw [hz,natDegree_zero] at he'
  contradiction

theorem Orbit.shifted [CharZero M] [IsAlgClosed M] [W.IsElliptic]
    (ho : Orbit B X) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (hs : s^2 = cubicRhs W d)
    (hd : d ∈ B) (h₂ : W.a₂ ∈ B) (h₄ : W.a₄ ∈ B) (h₆ : W.a₆ ∈ B)
    (hp : ∀ i, W.toAffine.Nonsingular (X i) (Y i))
    (hr : ProjectivePair z r) (hm : ∀ i, r i*(X i-d) = Y i-s) :
    Shifted (fun i => Point.some (hp i)) z :=
  shifted_of_slopes h₁ h₃ hs hp (fun i he => ho.outside i (he.symm ▸ hd))
    (ho.avoids hd h₂ h₄ h₆) hr hm

end Septic.Cubic
