import Septic.ExhaustPoles
import Septic.PlaceClass
import Septic.RelativeHurwitz
import Septic.SurfaceBase

/-! Записка 50. Кривая, допускающая доминирование прямой, имеет род нуль. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField
open scoped IntermediateField
variable {M : Type} [Field M]

theorem rational_genus_zero {F : Type} [Field F] [Algebra F M]
    [CharZero M] [IsAlgClosed F] {t : M} (ht : Transcendental F t) :
    CurveField F F⟮t⟯ ∧ gapGenus F F⟮t⟯ = 0 := by
  let R := F⟮t⟯
  have hh : CurveField F R := ⟨top_fg (fg_adjoin_of_finite (Set.finite_singleton t)),trdeg_singleton ht⟩
  let x : R := ⟨t,mem_adjoin_simple_self F t⟩
  have hx : Transcendental F x := fun ha => ht (ha.algHom R.val)
  have he : F⟮x⟯ = ⊤ := by
    apply IntermediateField.map_injective R.val
    rw [adjoin_map,Set.image_singleton]
    ext a
    exact ⟨fun ha => ⟨⟨a,ha⟩,trivial,rfl⟩,by rintro ⟨u,_,rfl⟩;exact u.property⟩
  obtain ⟨v,hv,ho⟩ := hh.pole_exists hx
  have hd : Module.finrank F⟮x⟯ R ≤ 1 := by rw [he,IntermediateField.finrank_top]
  have hp := hh.exhaust_poles hx hv (by decide : 0 < 1) hd (by omega)
  exact ⟨hh,Nat.eq_zero_of_not_pos (fun hg => Pic.no_simple_pole hh hg hv hp)⟩

theorem no_rational_cover {F A : Type} [Field F] [Algebra F M] [Field A] [Algebra F A]
    [CharZero F] [CharZero M] [CharZero A] [IsAlgClosed F] {t : M}
    (ht : Transcendental F t) (ha : CurveField F A) (j : A →ₐ[F] F⟮t⟯) :
    gapGenus F A = 0 := by
  letI : Algebra A F⟮t⟯ := j.toRingHom.toAlgebra
  letI : IsScalarTower F A F⟮t⟯ := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  obtain ⟨h,hg⟩ := rational_genus_zero ht
  have hb := ha.hurwitz_bound h
  by_contra hn
  have hh : (0:ℤ) ≤ 2*(gapGenus F A:ℤ)-2 := by omega
  have hf := (mul_nonneg (Int.natCast_nonneg (Module.finrank A F⟮t⟯)) hh).trans hb
  omega

end Septic.Descent
