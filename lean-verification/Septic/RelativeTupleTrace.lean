import Septic.OrbitGenus

/-! Записка 49, §7. След к полю постоянной кривой
на всей системе точек сразу. -/
namespace Septic.ConstantCurve
open IntermediateField WeierstrassCurve Affine Deformation Density InvariantForm Twist Cubic
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {ι : Type} {W : ι → WeierstrassCurve F} {L : IntermediateField F M} {u : M}

abbrev down (σ : M ≃ₐ[L] M) : M →ₐ[F] M := (σ.restrictScalars F).toAlgHom

theorem finite_point_orbit (hd : Algebra.trdeg F M = 1) (hu : Transcendental F u)
    (hl : u ∈ L) {V : WeierstrassCurve F} (P : Points V M) :
    (Set.range fun σ : M ≃ₐ[L] M => Point.map (down σ) P).Finite := by
  cases P with
  | zero =>
    apply (Set.finite_singleton 0).subset
    rintro _ ⟨σ,rfl⟩
    exact map_zero _
  | @some x y h =>
    obtain ⟨S,hS,he⟩ := Deformation.finite_coordinates hd hu x
    apply (finite_axes _ hS).subset
    rintro _ ⟨σ,rfl⟩
    exact ⟨_,he (down σ) (σ.commutes (⟨u,hl⟩ : L)),rfl⟩

theorem finite_tuple_orbit [Fintype ι] (hd : Algebra.trdeg F M = 1) (hu : Transcendental F u)
    (hl : u ∈ L) (X : Family W M) :
    (Set.range fun σ : M ≃ₐ[L] M => act W (down σ) X).Finite := by
  let T (i) := Set.range fun σ : M ≃ₐ[L] M => Point.map (down σ) (X i)
  have he (i) : (T i).Finite := finite_point_orbit hd hu hl (X i)
  apply (Set.Finite.pi he).subset
  rintro _ ⟨σ,rfl⟩ i _
  exact ⟨σ,rfl⟩

theorem tuple_trace [Fintype ι] (hd : Algebra.trdeg F M = 1) (hu : Transcendental F u)
    (hl : u ∈ L) (X : Family W M) :
    ∃ Y : Family W M, (∀ σ : M ≃ₐ[L] M, act W (down σ) Y = Y) ∧
      ∀ f : Family W M →+ M, (∀ σ : M ≃ₐ[L] M, f (act W (down σ) X) = f X) →
        ∃ n : ℕ, n ≠ 0 ∧ f Y = n • f X := by
  let S := (finite_tuple_orbit hd hu hl X).toFinset
  have hs (Z) : Z ∈ S ↔ ∃ σ : M ≃ₐ[L] M, act W (down σ) X = Z :=
    Set.Finite.mem_toFinset _
  refine ⟨∑ T ∈ S, T,?_,?_⟩
  · intro σ
    rw [map_sum]
    have hm : Set.MapsTo (act W (down σ)) (↑S : Set (Family W M)) ↑S := by
      intro Z hZ
      obtain ⟨τ,rfl⟩ := (hs Z).mp hZ
      exact (hs _).mpr ⟨τ.trans σ,funext fun i => (Point.map_map (down τ) (down σ) (X i)).symm⟩
    have hi : Function.Injective (act W (down σ)) := by
      intro U V he
      exact funext fun i => Point.map_injective (down σ) (congrFun he i)
    have he : S.image (act W (down σ)) = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hm)
        (Finset.card_image_of_injective _ hi).ge
    exact (Finset.sum_image hi.injOn (s := S) (f := id)).symm.trans
      (congrArg (fun T => ∑ R ∈ T, id R) he)
  intro f hf
  have hn : S.Nonempty := ⟨_,(hs _).mpr ⟨AlgEquiv.refl,rfl⟩⟩
  refine ⟨S.card,(Finset.card_pos.mpr hn).ne',?_⟩
  rw [map_sum,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro Z hZ
  obtain ⟨σ,rfl⟩ := (hs Z).mp hZ
  exact hf σ

end Septic.ConstantCurve
