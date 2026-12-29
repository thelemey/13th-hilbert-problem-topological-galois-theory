import Septic.GeneralImage
import Mathlib.Data.Set.Finite.Lattice

/-! Записка 49, §7. У естественного гомоморфизма, переводящего
хотя бы одну общую точку в общую, ядро конечно. -/
namespace Septic.Deformation
open Polynomial WeierstrassCurve Affine Quarter IntermediateField Cubic
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    {W V : WeierstrassCurve F} {x r : M}

omit [IsAlgClosed M] in
theorem finite_axes (W : WeierstrassCurve M) {S : Set M} (h : S.Finite) :
    {P : W.toAffine.Point | ∃ x ∈ S, axis P = some x}.Finite := by
  let T (a : M) := {P : W.toAffine.Point | axis P = some a}
  have ht (a) : (T a).Finite := by
    rcases (T a).eq_empty_or_nonempty with h|⟨P,hP⟩
    · rw [h]; exact Set.finite_empty
    apply (Set.finite_singleton (-P)).insert P |>.subset
    intro Q hQ
    exact (axis_fiber Q P).mp (Eq.trans hQ (Eq.symm hP))
  exact (h.biUnion (t := T) fun a _ => ht a).subset fun P ⟨x,hx,he⟩ =>
    Set.mem_biUnion hx he

omit [IsAlgClosed M] in
theorem finite_coordinates (hd : Algebra.trdeg F M = 1) (hr : Transcendental F r) (x : M) :
    ∃ S : Set M, S.Finite ∧ ∀ σ : M →ₐ[F] M, σ r = r → σ x ∈ S := by
  let K := F⟮r⟯
  have hb : IsTranscendenceBasis F ![r] :=
    (algebraicIndependent_iff_transcendental.mpr hr).isTranscendenceBasis_of_trdeg_le_of_finite
      (by simp [hd])
  letI : Algebra.IsAlgebraic K M := by
    have hh := hb.isAlgebraic_field
    rw [show Set.range ![r] = {r} by ext z; simp [eq_comm]] at hh
    exact hh
  refine ⟨(minpoly K x).rootSet M,Set.toFinite _,fun σ hσ => ?_⟩
  let φ : M →ₐ[K] M := ⟨σ.toRingHom,fun y => by
    change σ (y:M) = (y:M)
    refine adjoin_induction F (p := fun z _ => σ z = z) ?_ σ.commutes ?_ ?_ ?_ y.property
    · rintro _ rfl; exact hσ
    · intro a b _ _ ha hb; rw [map_add,ha,hb]
    · intro a _ ha; rw [map_inv₀,ha]
    · intro a b _ _ ha hb; rw [map_mul,ha,hb]⟩
  rw [mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))]
  exact (aeval_algHom_apply φ x _).trans (by rw [minpoly.aeval,map_zero])

theorem Natural.finite_kernel (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    {f : Points W M →+ Points V M} (h : Natural f)
    {P : Points W M} (hp : Moves F P) (hq : Moves F (f P)) : (f.ker : Set (Points W M)).Finite := by
  obtain ⟨r,hr,ht⟩ := hq
  obtain ⟨x,hx,htt⟩ := hp
  obtain ⟨S,hs,hS⟩ := finite_coordinates hd ht x
  apply Set.Finite.of_finite_image (f := fun C => P+C) _ (fun _ _ _ _ he => add_left_cancel he)
  apply (finite_axes (W.baseChange M) hs).subset
  rintro _ ⟨C,hC,rfl⟩
  have hz : f C = 0 := hC
  have hm : Moves F P := ⟨x,hx,htt⟩
  have hc : ¬Moves F C := by
    intro hh
    obtain ⟨σ,hσ⟩ := point_conjugacy hd hh hm
    have hu := h σ C
    rw [hσ,hz,map_zero] at hu
    rw [hu] at hr
    contradiction
  obtain ⟨σ,hσ⟩ := point_conjugacy hd hm (moves_add hd hf hm hc)
  have he : Point.map σ (f P) = f P := by rw [← h σ,hσ,map_add,hz,add_zero]
  have axis_map {U : WeierstrassCurve F} (R : Points U M) {t : M} (h : axis R = some t) :
      axis (Point.map σ R) = some (σ t) := by
    cases R with
    | zero => contradiction
    | some hh =>
      rw [Point.map_some]
      exact congrArg Option.some (congrArg σ (Option.some.inj h))
  have hs' := axis_map _ hr
  rw [he,hr] at hs'
  exact ⟨_,hS σ (Option.some.inj hs'.symm),(congrArg axis hσ.symm).trans (axis_map _ hx)⟩

end Septic.Deformation
