import Septic.TorsionCentralizer
import Septic.MovingRelations

/-! Записка 49, §7. След по стабилизатору общей точки.
Конечность нужна только для орбиты одной точки в цели. -/
namespace Septic.Deformation
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist Finset
open scoped Classical
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {W V : WeierstrassCurve F} {P : Points W M}

abbrev VariationSpace (V : WeierstrassCurve F) (M : Type) [Field M] [Algebra F M] :=
  (M →ₐ[F] M) → Points V M

noncomputable abbrev δ (V : WeierstrassCurve F) (M : Type) [Field M] [Algebra F M] :=
  variations (M := M) F V

def orbitAt (P : Points W M) (Y : Points V M) : Set (Points V M) :=
  {R | ∃ σ : M →ₐ[F] M, Point.map σ P = P ∧ Point.map σ Y = R}

theorem finite_at (hd : Algebra.trdeg F M = 1) (hp : Moves F P) (Y : Points V M) :
    (orbitAt P Y).Finite := by
  obtain ⟨x,hx,ht⟩ := hp
  cases Y with
  | zero =>
    apply (Set.finite_singleton 0).subset
    rintro _ ⟨σ,_,rfl⟩
    exact map_zero _
  | @some r s hh =>
    obtain ⟨S,hS,he⟩ := finite_coordinates hd ht r
    apply (finite_axes _ hS).subset
    rintro _ ⟨σ,hσ,rfl⟩
    have hu := axis_map σ P
    rw [hσ,hx] at hu
    exact ⟨_,he σ (Option.some.inj hu.symm),rfl⟩

theorem point_trace (hd : Algebra.trdeg F M = 1) (hp : Moves F P) (Y : Points V M)
    (hy : ∀ σ : M →ₐ[F] M, Point.map σ P = P → δ V M (Point.map σ Y) = δ V M Y) :
    ∃ (n : ℕ) (Z : Points V M), n ≠ 0 ∧ δ V M Z = n • δ V M Y ∧
      ∀ σ : M →ₐ[F] M, Point.map σ P = P → Point.map σ Z = Z := by
  let S := (finite_at hd hp Y).toFinset
  have hs (R) : R ∈ S ↔ R ∈ orbitAt P Y := Set.Finite.mem_toFinset _
  have hn : S.Nonempty :=
    ⟨Y,(hs Y).mpr ⟨AlgHom.id F M,by cases P <;> rfl,by cases Y <;> rfl⟩⟩
  refine ⟨S.card,∑ R ∈ S, R,(card_pos.mpr hn).ne',?_,?_⟩
  · rw [map_sum,← sum_const]
    apply sum_congr rfl
    intro R hR
    obtain ⟨σ,hσ,rfl⟩ := (hs R).mp hR
    exact hy σ hσ
  intro σ hσ
  rw [map_sum]
  have hm : Set.MapsTo (Point.map σ) (↑S : Set (Points V M)) ↑S := by
    intro R hR
    obtain ⟨τ,hτ,rfl⟩ := (hs R).mp hR
    exact (hs _).mpr ⟨σ.comp τ,by rw [← Point.map_map,hτ,hσ],(Point.map_map ..).symm⟩
  have he : S.image (Point.map σ) = S :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hm) (card_image_of_injective _
      (Point.map_injective σ)).ge
  exact (sum_image (Point.map_injective σ).injOn (s := S) (f := id)).symm.trans
    (congrArg (fun T => ∑ R ∈ T, id R) he)

end Septic.Deformation
