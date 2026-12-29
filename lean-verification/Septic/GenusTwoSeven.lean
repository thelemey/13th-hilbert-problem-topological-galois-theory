import Septic.GenusOneEquation
import Septic.FixedShortPoint
import Septic.LowDegreeMotion
import Septic.PositiveSeven

/-! Записка 50. Верное действие A₇ исключает также род один. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}
open WeierstrassCurve Affine InvariantForm Deformation
variable {W : WeierstrassCurve F} {d : Derivation F M M} {P : Points W M}

variable [IsAlgClosed F] [CharZero F] [CharZero M]

theorem genus_two_seven (h : CurveField F M)
    (ρ : A7 →* (M ≃ₐ[F] M)) (hf : Function.Injective ρ) : 2 ≤ gapGenus F M := by
  have hg' := positive_seven h ρ hf
  by_contra! hn
  have hg : gapGenus F M = 1 := by omega
  obtain ⟨v,hv⟩ := h.has_place
  obtain ⟨x,y,A,B,hx,he⟩ := genus_one_equation h hg hv
  have hs := short_smooth h hg' hv hx he
  have ht := hx.transcendental hv (by decide)
  have hy := short_ordinate ht he
  have hxy := short_point hy he
  let P : Points (shortW A B) M := Point.some hxy
  obtain ⟨d,hd⟩ := h.derivation
  have hp := short_rate_ne (A:=A) (B:=B) (Q:=P) h hd ⟨x,rfl,ht⟩
  have hr : RegularForm d (rate d P) := regular_short h hd hs hy he
  have hs' (g) : RegularForm d (rate d (Point.map (ρ g).toAlgHom P)) := by
    change RegularForm d (d (ρ g x)/ρ g y)
    exact regular_short h hd hs ((map_ne_zero (ρ g)).mpr hy)
      (by simpa only [map_pow,map_add,map_mul,AlgEquiv.commutes] using congrArg (ρ g) he)
  obtain ⟨g,hm⟩ := low_degree_motion h hv hx ρ hf
  have hu : Point.map (ρ g).toAlgHom (Point.some hxy) = Point.some hxy :=
    fixed_short_point (P:=P) h hg hd ρ hp hr hs' g
  rw [Point.map_some,Point.some.injEq] at hu
  exact hm hu.1

theorem genus_two_seven_over {J : Type} [Field J] [Algebra F J] [Algebra J M]
    [IsScalarTower F J M] (h : CurveField F M)
    (π : A7 ≃* (M ≃ₐ[J] M)) : 2 ≤ gapGenus F M := by
  let ρ : A7 →* (M ≃ₐ[F] M) :=
    { toFun := fun g => (π g).restrictScalars F
      map_one' := by rw [map_one];rfl
      map_mul' := by intro g r;rw [map_mul];rfl }
  apply genus_two_seven h ρ
  intro g r he
  apply π.injective
  exact AlgEquiv.ext (fun u => DFunLike.congr_fun he u)

end Septic.Descent
