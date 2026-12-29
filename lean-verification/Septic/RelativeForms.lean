import Septic.RelativeTupleTrace

/-! Записка 49, §7. Равенство линейной комбинации форм
форме с постоянной кривой влечёт зануление комбинации. -/
namespace Septic.ConstantCurve
open IntermediateField WeierstrassCurve Affine Deformation Density InvariantForm Twist Cubic
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {ι : Type} {W : ι → WeierstrassCurve F} {L : IntermediateField F M} {u : M}

def NoPointOver (W : WeierstrassCurve F) (L : IntermediateField F M) : Prop :=
  ∀ P : Points W M, abscissa P ∈ L → ordinate P ∈ L → ¬ Moves F P

theorem rate_zero (hf : algebraicClosure F M = ⊥) (d : Derivation F M M)
    {V : WeierstrassCurve F} {P : Points V M} (h : ¬ Moves F P) :
    rate d P = 0 := by
  cases P with
  | zero => rfl
  | @some x y hp =>
    have hx : IsAlgebraic F x := by
      by_contra ht
      exact h ⟨x,rfl,ht⟩
    obtain ⟨c,rfl⟩ := mem_bot.mp (hf ▸ (mem_algebraicClosure_iff.mpr hx))
    change d (algebraMap F M c)/y = 0
    rw [d.map_algebraMap,zero_div]

theorem trace_constant [IsGalois L M] (h : ∀ i, NoPointOver (W i) L)
    {Y : Family W M} (he : ∀ σ : M ≃ₐ[L] M, act W (down σ) Y = Y)
    (i) : ¬ Moves F (Y i) := by
  have hh (σ : M ≃ₐ[L] M) : Point.map (down σ) (Y i) = Y i := congrFun (he σ) i
  apply h i
  · apply Diagram.mem_of_invariant
    intro σ
    have hu := congrArg abscissa (hh σ)
    exact (show σ (abscissa (Y i)) = abscissa (Point.map (down σ) (Y i)) from by
      cases Y i
      · exact map_zero σ
      · rfl).trans hu
  · apply Diagram.mem_of_invariant
    intro σ
    have hu := congrArg ordinate (hh σ)
    exact (show σ (ordinate (Y i)) = ordinate (Point.map (down σ) (Y i)) from by
      cases Y i
      · exact map_zero σ
      · rfl).trans hu

variable [CharZero M]

theorem fixed_rate (ht : Algebra.trdeg F M = 1) (hu : Transcendental F u)
    (hl : u ∈ L) {d : Derivation F M M} (hd : d u = 1)
    (σ : M ≃ₐ[L] M) {V : WeierstrassCurve F} (P : Points V M) :
    rate d (Point.map (down σ) P) = σ (rate d P) := by
  have hb : IsTranscendenceBasis F ![u] :=
    (algebraicIndependent_iff_transcendental.mpr hu).isTranscendenceBasis_of_trdeg_le_of_finite
      (by simp [ht])
  have he : σ u = u := σ.commutes (⟨u,hl⟩ : L)
  cases P with
  | zero => exact (map_zero _).symm
  | @some x y hp =>
    have hh : σ (d x) = d (σ x) := Diagram.fixed_derivative hb (σ.restrictScalars F) d
      (fun i => by fin_cases i; exact he)
      (fun i => by fin_cases i; change σ (d u) = d u; rw [hd,map_one]) x
    change d (σ x)/σ y = σ (d x/y)
    rw [map_div₀,hh]

theorem vanishing [Fintype ι] [IsAlgClosed M] (ht : Algebra.trdeg F M = 1)
    (hf : algebraicClosure F M = ⊥) (hL : CurveField F L) (hu : Transcendental F u)
    (hl : u ∈ L) {d : Derivation F M M} (hd : d u = 1)
    (hw : ∀ i, Fixed d ((W i).baseChange M)) (h : ∀ i, NoPointOver (W i) L)
    (X : Family W M) (a : ι → F) (ha : ∑ i, a i • rate d (X i) ∈ L) :
    ∑ i, a i • rate d (X i) = 0 := by
  letI := over_curve ht L hL
  letI : IsAlgClosure L M := ⟨inferInstance,inferInstance⟩
  letI : IsGalois L M := ⟨⟩
  obtain ⟨Y,hY,hf'⟩ := tuple_trace ht hu hl X
  let f := testForm hw a
  have hs (σ : M ≃ₐ[L] M) : f (act W (down σ) X) = f X := by
    have he : σ (f X) = f X := σ.commutes (⟨_,ha⟩ : L)
    refine Eq.trans ?_ he
    change ∑ i, a i • rate d (Point.map (down σ) (X i)) = σ (∑ i, a i • rate d (X i))
    have hc (c : F) : σ (algebraMap F M c) = algebraMap F M c :=
      (σ.restrictScalars F).commutes c
    simp only [map_sum,fixed_rate ht hu hl hd,Algebra.smul_def,map_mul,hc]
  obtain ⟨n,hn,he⟩ := hf' f hs
  have hz : f Y = 0 := by
    change ∑ i, a i • rate d (Y i) = 0
    simp only [fun i => rate_zero hf d (trace_constant h hY i),smul_zero,Finset.sum_const_zero]
  rw [nsmul_eq_mul,hz] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr hn)

end Septic.ConstantCurve
