import Septic.TupleDivision

/-! Записка 49, §7. Разности внутри слоёв над одной кривой порождают подгруппу с фактором ограниченной экспоненты. -/
namespace Septic.ConstantCurve
open IntermediateField WeierstrassCurve Affine Deformation Density InvariantForm Twist Cubic
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {ι : Type} {W : ι → WeierstrassCurve F} {L : IntermediateField F M} {u : M}

variable [Fintype ι]

theorem invariant_orbit (hd : Algebra.trdeg F M = 1) (hu : Transcendental F u)
    (hl : u ∈ L) (X : Family W M) :
    ∃ S : Finset (Family W M), S.Nonempty ∧
      (∀ Z ∈ S, ∃ σ : M ≃ₐ[L] M, act W (down σ) X = Z) ∧
      ∀ σ : M ≃ₐ[L] M, act W (down σ) (∑ T ∈ S, T) = ∑ T ∈ S, T := by
  let S := (finite_tuple_orbit hd hu hl X).toFinset
  have hs (Z) : Z ∈ S ↔ ∃ σ : M ≃ₐ[L] M, act W (down σ) X = Z :=
    Set.Finite.mem_toFinset _
  refine ⟨S,⟨_,(hs _).mpr ⟨AlgEquiv.refl,rfl⟩⟩,fun Z => (hs Z).mp,?_⟩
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

def SameFiber (L : IntermediateField F M) (X : Family W M) (H : AddSubgroup (Family W M)) :=
  ∀ (σ : M →ₐ[F] M) (τ : M ≃ₐ[L] M), act W (σ.comp (down τ)) X - act W σ X ∈ H

theorem SameFiber.contains_multiple [CharZero M] [IsAlgClosed F] [IsAlgClosed M]
    (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥) (hL : CurveField F L)
    (h : ∀ i, NoPointOver (W i) L) {X : Family W M} (hg : Generates X)
    {H : AddSubgroup (Family W M)} (hs : SameFiber L X H) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ Y : Family W M, n • Y ∈ H := by
  letI := over_curve hd L hL
  letI : IsAlgClosure L M := ⟨inferInstance,inferInstance⟩
  letI : IsGalois L M := ⟨⟩
  obtain ⟨d,hd'⟩ := hL.derivation
  obtain ⟨z,hz,_⟩ := moving_transcendental hd'
  have hu : Transcendental F (z:M) := fun h =>
    hz ((isAlgebraic_algHom_iff L.val L.val.injective).mp h)
  obtain ⟨S,hS,he,ht⟩ := invariant_orbit hd hu z.property X
  let Y := ∑ Z ∈ S, Z
  have hc : ∀ i, ¬ Moves F (Y i) := trace_constant h ht
  have hh (σ : M →ₐ[F] M) : Y - S.card • act W σ X ∈ H := by
    have hu' : act W σ Y = Y := funext fun i => fixes hf (hc i) σ
    rw [← hu']
    unfold Y
    rw [map_sum,← Finset.sum_const,← Finset.sum_sub_distrib]
    apply H.sum_mem
    intro Z hZ
    obtain ⟨τ,rfl⟩ := he Z hZ
    rw [show act W σ (act W (down τ) X) = act W (σ.comp (down τ)) X from
      funext fun _ => Point.map_map ..]
    exact hs σ τ
  let f : Family W M →+ Family W M := S.card • AddMonoidHom.id _
  have hi : ⊤ ≤ H.comap f := by
    rw [← show AddSubgroup.closure (Set.range fun σ : M →ₐ[F] M => act W σ X - X) = ⊤ from hg,
      AddSubgroup.closure_le]
    rintro _ ⟨σ,rfl⟩
    change S.card • (act W σ X-X) ∈ H
    rw [smul_sub]
    have hid : act W (AlgHom.id F M) X = X := by
      funext i
      change Point.map (AlgHom.id F M) (X i) = X i
      cases X i <;> rfl
    have he' : Y - S.card • X ∈ H := hid ▸ hh (AlgHom.id F M)
    simpa only [sub_sub_sub_cancel_left] using H.sub_mem he' (hh σ)
  exact ⟨S.card,(Finset.card_pos.mpr hS).ne',fun Z => hi (show Z ∈
    (⊤ : AddSubgroup (Family W M)) from trivial)⟩

end Septic.ConstantCurve
