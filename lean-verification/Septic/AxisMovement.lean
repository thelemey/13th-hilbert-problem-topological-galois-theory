import Septic.CubicTransport

/-! Записка 49, §6. Критерий постоянства точки на кубике,
определённой над относительными константами. -/
namespace Septic.Cubic
open scoped Classical
open Polynomial WeierstrassCurve Affine Quarter IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {W : WeierstrassCurve F} {x y : M}

def Moves (F : Type) [Field F] [Algebra F M] {V : WeierstrassCurve M}
    (P : V.toAffine.Point) : Prop := ∃ x, axis P = some x ∧ Transcendental F x

theorem scalar_movement [IsAlgClosed M] (hd : Algebra.trdeg F M = 1)
    (hx : Transcendental F x) : ∃ σ : M →ₐ[F] M, σ x ≠ x := by
  have ht : Transcendental F (x+1) := by
    intro he
    apply hx
    simpa using he.sub (isAlgebraic_one (R := F) (A := M))
  obtain ⟨σ,hσ⟩ := Curve.transport hd hx ht
    (aeval x : F[X] →ₐ[F] M).toRingHom (aeval (x+1) : F[X] →ₐ[F] M).toRingHom
    (fun _ => rfl) (fun _ => rfl)
  have he : σ x = x+1 := by simpa using hσ X
  exact ⟨σ,by simp [he]⟩

theorem ordinate_algebraic {a : F}
    (h : (W.baseChange M).toAffine.Nonsingular (algebraMap F M a) y) :
    IsAlgebraic F y := by
  let p := X^2 + C (W.a₁*a+W.a₃)*X - C (a^3+W.a₂*a^2+W.a₄*a+W.a₆)
  refine ⟨p,?_,?_⟩
  · intro he
    have hc := congrArg (fun q : F[X] => q.coeff 2) he
    simp only [p,coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_zero] at hc
    norm_num at hc
  · have he := (equation_iff ..).mp h.1
    simp only [p,map_add,map_mul,map_sub,map_pow,aeval_X,aeval_C,add_mul,← add_assoc]
    exact sub_eq_zero.mpr he

theorem fixes (hf : algebraicClosure F M = ⊥)
    {P : (W.baseChange M).toAffine.Point} (h : ¬ Moves F P) (σ : M →ₐ[F] M) :
    Point.map σ P = P := by
  cases P with
  | zero => rfl
  | @some x y hp =>
    have hx : IsAlgebraic F x := by
      by_contra hn
      exact h ⟨x,rfl,hn⟩
    have hr (a : M) (ha : IsAlgebraic F a) : ∃ b, algebraMap F M b = a :=
      mem_bot.mp (hf ▸ (mem_algebraicClosure_iff.mpr ha))
    obtain ⟨u,rfl⟩ := hr x hx
    obtain ⟨v,rfl⟩ := hr y (ordinate_algebraic hp)
    rw [Point.map_some,Point.some.injEq]
    exact ⟨σ.commutes u,σ.commutes v⟩

theorem not_moves_of_fixed [IsAlgClosed M] (hd : Algebra.trdeg F M = 1)
    {P : (W.baseChange M).toAffine.Point} (h : ∀ σ : M →ₐ[F] M, Point.map σ P = P) :
    ¬ Moves F P := by
  rintro ⟨x,hx,ht⟩
  obtain ⟨σ,hσ⟩ := scalar_movement hd ht
  have he := h σ
  cases P with
  | zero => contradiction
  | @some u v hp =>
    rw [Point.map_some,Point.some.injEq] at he
    exact hσ (by rw [← Option.some.inj (show some u = some x from hx)]; exact he.1)

end Septic.Cubic
