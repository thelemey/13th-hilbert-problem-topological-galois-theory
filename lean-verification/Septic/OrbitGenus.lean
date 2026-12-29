import Septic.FieldOfPoints
import Septic.RateDescent
import Septic.RegularSpeed

/-! Записка 49, §7. Нижняя оценка рода любого поля кривой,
содержащего координаты четырнадцати точек. -/
namespace Septic.InvariantForm
open WeierstrassCurve Affine
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M]

open IntermediateField Deformation Density Cubic Twist
variable {ι : Type} {W : ι → WeierstrassCurve F}

theorem orbit_moves (hf : algebraicClosure F M = ⊥)
    {X : Family W M} (hg : Generates X) (i : ι) (h : ∃ T : Points (W i) M, Moves F T) :
    Moves F (X i) := by
  by_contra hn
  let f : Family W M →+ Points (W i) M :=
    { toFun := fun Y => Y i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hk : ⊤ ≤ f.ker := by
    rw [← show AddSubgroup.closure (Set.range fun σ : M →ₐ[F] M => act W σ X - X) = ⊤ from hg,
      AddSubgroup.closure_le]
    rintro _ ⟨σ,rfl⟩
    exact sub_eq_zero.mpr (fixes hf hn σ)
  obtain ⟨T,hT⟩ := h
  have hz : singlePoint W M i T i = 0 := hk (show singlePoint W M i T ∈
    (⊤ : AddSubgroup (Family W M)) from trivial)
  have he : T = 0 := by simpa [singlePoint,axisHom] using hz
  rw [he] at hT
  exact not_moves_zero _ _ hT

variable [CharZero F] [CharZero M] [IsAlgClosed F] [IsAlgClosed M] [Fintype ι]

theorem orbit_genus (ht : Algebra.trdeg F M = 1)
    (hw : ∀ i, ∃ p : F, p ≠ 0 ∧ p ≠ 1728 ∧ W i = model p)
    {X : Family W M} (hg : Generates X)
    {K : IntermediateField F M} (hc : CurveField F K) (hk : pointField X ≤ K) :
    Fintype.card ι ≤ gapGenus F K := by
  obtain ⟨d,hd⟩ := hc.derivation
  obtain ⟨Y,hY⟩ := pointField_descent hk
  apply hc.forms_le hd _ (independent_over ht hc hd hw hg Y hY)
  intro i
  have hh (V : WeierstrassCurve F) (p : F) (ha : p ≠ 0) (hb : p ≠ 1728)
      (he : V = model p) (T : Points V K) : RegularForm d (rate d T) := by
    subst V
    exact regular_model hc hd ha hb T
  obtain ⟨p,ha,hb,he⟩ := hw i
  exact hh _ _ ha hb he _

omit [Fintype ι] in
theorem fourteen_genus (ht : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    {p q : F} (hp : p ≠ 0) (hp' : p ≠ 1728) (hq : q ≠ 0) (hq' : q ≠ 1728)
    {P : Label → Points (model p) M} {Q : Label → Points (model q) M}
    (hg : Generates (fourteen P Q)) (K : IntermediateField F M) (hfg : K.FG)
    (hk : pointField (fourteen P Q) ≤ K) : CurveField F K ∧ 14 ≤ gapGenus F K := by
  have hm := orbit_moves hf hg (.inl 0) (model_doubles ht hf hp hp').1
  have hc := pointField_curve ht hfg hk hm
  have hw (i) : ∃ a : F, a ≠ 0 ∧ a ≠ 1728 ∧ models (model p) (model q) i = model a := by
    rcases i with _|_
    · exact ⟨p,hp,hp',rfl⟩
    · exact ⟨q,hq,hq',rfl⟩
  have hu := orbit_genus ht hw hg hc hk
  exact ⟨hc,by simpa [Label,Fintype.card_sum] using hu⟩

end Septic.InvariantForm
