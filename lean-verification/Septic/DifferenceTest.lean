import Septic.SynchronizedPoints

/-! Записка 49, §6. Критерий непостоянства разности на постоянной
кубике. От проекций нужны только их значения в семи точках. -/
namespace Septic.Cubic
open WeierstrassCurve Affine Quarter IntermediateField
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M] [CharZero M]
    {W : WeierstrassCurve F} {V : WeierstrassCurve M} {x t : Label → M}

def Shifted (P : Label → V.toAffine.Point) (x : Label → M) : Prop :=
  ∃ A : V.toAffine.Point, Projects (fun i => P i - A) x

theorem difference_test (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hw : W.baseChange M = V) {P : Label → V.toAffine.Point}
    (hp : Shifted P x) (hq : Shifted P t)
    (hx : ∃ i, Transcendental F (normalized x i))
    (ht : ∃ i, Transcendental F (normalized t i))
    (ha : Hamilton x) (hs : SimpleHessian t) : ∃ i, Moves F (P i-P 0) := by
  subst V
  obtain ⟨A,hA⟩ := hp
  obtain ⟨B,hB⟩ := hq
  by_contra! hh
  have he (i) : P i-A-(P 0-A) = P i-B-(P 0-B) := by abel
  have hu (i) : ¬ Moves F (P i-A-(P 0-A)) := by
    rw [sub_sub_sub_cancel_right]
    exact hh i
  obtain ⟨σ,hσ⟩ := synchronize hd hf he hu hA hB hx ht
  exact hs.no_hamilton (hσ.hamiltonian (ha.map σ.toRingHom))

end Septic.Cubic
