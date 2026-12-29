import Septic.RateIndependent
import Septic.AlgebraicDerivation
import Septic.FormDimension

/-! Записка 49, §7. Спуск линейной независимости
в любое поле функции одной переменной, где определены все точки. -/
namespace Septic.InvariantForm
open WeierstrassCurve Affine
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M]

open IntermediateField Deformation Density Twist

theorem over_curve (ht : Algebra.trdeg F M = 1) (K : IntermediateField F M)
    (hK : CurveField F K) : Algebra.IsAlgebraic K M := by
  rw [← trdeg_eq_zero_iff]
  by_contra hn
  have hh := add_le_add (le_refl (Algebra.trdeg F K)) (Cardinal.one_le_iff_ne_zero.mpr hn)
  rw [trdeg_add_eq,ht,hK.trdeg] at hh
  norm_num at hh

theorem transport_rate {K : IntermediateField F M} {d : Derivation F K K}
    {D : Derivation F M M} (h : ∀ a : K, D (algebraMap K M a) = algebraMap K M (d a))
    {W : WeierstrassCurve F} (P : Points W K) :
    rate D (Point.map K.val P) = K.val (rate d P) := by
  cases P with
  | zero => exact (map_zero _).symm
  | @some x y hp =>
    change D (algebraMap K M x)/K.val y = K.val (d x/y)
    rw [h,map_div₀]; rfl

variable [CharZero F] [CharZero M] [IsAlgClosed M] {ι : Type} [Fintype ι]

theorem model_nonzero (ht : Algebra.trdeg F M = 1)
    {d : Derivation F M M} (hd : d ≠ 0) {p : F} (hp : p ≠ 0) (hp' : p ≠ 1728) :
    ∃ T : Points (model p) M, rate d T ≠ 0 := by
  obtain ⟨x,y,h,hx,_⟩ := general_point ht hp hp'
  have hy : y ≠ 0 := by
    intro hy
    have hu := equation_model h
    apply avoids_cubic hx (u := algebraMap F M p/(1728-algebraMap F M p)) (by
      simpa only [map_div₀,map_sub,map_ofNat] using
        (isAlgebraic_algebraMap (A := M) (p/(1728-p))))
    exact hu.symm.trans (by rw [hy]; ring)
  exact ⟨Point.some h,div_ne_zero (rate_nonzero ht hd hx) hy⟩

theorem independent_over (ht : Algebra.trdeg F M = 1)
    {K : IntermediateField F M} (hK : CurveField F K)
    {d : Derivation F K K} (hd : d ≠ 0) {W : ι → WeierstrassCurve F}
    (hw : ∀ i, ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ W i = model p)
    {X : Family W M} (hg : Generates X) (Y : Family W K)
    (hy : ∀ i, Point.map K.val (Y i) = X i) :
    LinearIndependent F (fun i => rate d (Y i)) := by
  letI := over_curve ht K hK
  obtain ⟨D,hD⟩ := extend_algebraic (M := M) d
  have hn : D ≠ 0 := by
    intro hz
    apply hd
    apply Derivation.ext
    intro x
    apply (algebraMap K M).injective
    rw [← hD,hz,Derivation.zero_apply,Derivation.zero_apply,map_zero]
  have hi := rate_independent ht hn (W := W)
    (fun i => by obtain ⟨p,_,_,hp⟩ := hw i; rw [hp]; exact fixed_model _ _)
    (fun i => by obtain ⟨p,ha,hb,hp⟩ := hw i; rw [hp]; exact model_nonzero ht hn ha hb) hg
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp hi c
  have he (i) : rate D (X i) = K.val (rate d (Y i)) := by
    rw [← hy i,transport_rate hD]
  simp only [he]
  simpa only [map_sum,map_smul,map_zero] using congrArg K.val.toLinearMap hc

end Septic.InvariantForm
