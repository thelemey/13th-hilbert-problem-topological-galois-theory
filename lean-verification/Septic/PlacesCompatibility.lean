import Septic.PlacesPairMap
import Septic.PlacesRationalAction

/-! Записка 59. §5. Согласованность замены параметров с редукцией всего поля рациональных функций. -/
namespace Septic.Places
open IntermediateField
open scoped Classical IntermediateField
variable {F M k : Type} [Field F] [Field M] [Field k]
    [Algebra F M] [Algebra F k] {u h : M} {a b : k}
open Torus
variable {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra k Ω] [Algebra F Ω]
    [IsScalarTower F k Ω] [IsScalarTower F M Ω] {V : ValuationSubring Ω} {t : Ω}

theorem pair_compatibility (e : F⟮u,h⟯ ≃ₐ[F] F⟮a,b⟯)
    (hu : (e ⟨u,mem_adjoin_pair_left F u h⟩).val = a)
    (hh : (e ⟨h,mem_adjoin_pair_right F u h⟩).val = b)
    (j : M →+* Resid V) (hj : ∀ c, Reduces V (algebraMap M Ω c) (j c))
    (ha : algebraMap k Ω a = algebraMap M Ω u)
    (hb : algebraMap k Ω b = t + algebraMap M Ω h) (hz : Reduces V t 0)
    (c : F⟮u,h⟯) :
    Reduces V (algebraMap k Ω (e c).val) (j c.val) ∧
      algebraMap k Ω (e c).val ∈ generated M ![t] := by
  let H := generated M ![t]
  let i := (algebraMap k Ω).comp (F⟮a,b⟯.val.toRingHom.comp e.toRingHom)
  suffices ∀ x (hx : x ∈ F⟮u,h⟯), Reduces V (i ⟨x,hx⟩) (j x) ∧ i ⟨x,hx⟩ ∈ H from
    this c.val c.property
  intro x hx
  induction hx using adjoin_induction with
  | mem x hx =>
    rcases hx with hx|hx
    · subst x
      rw [show i ⟨u,mem_adjoin_pair_left F u h⟩ = algebraMap M Ω u from
        (congrArg (algebraMap k Ω) hu).trans ha]
      exact ⟨hj _,H.algebraMap_mem _⟩
    have he := Set.mem_singleton_iff.mp hx
    subst x
    rw [show i ⟨h,mem_adjoin_pair_right F u h⟩ = t + algebraMap M Ω h from
      (congrArg (algebraMap k Ω) hh).trans hb]
    exact ⟨by simpa only [zero_add] using hz.add (hj h),
      H.add_mem (input_mem M t) (H.algebraMap_mem _)⟩
  | algebraMap c =>
    have eq : i (algebraMap F F⟮u,h⟯ c) = algebraMap M Ω (algebraMap F M c) := by
      change algebraMap k Ω (e (algebraMap F F⟮u,h⟯ c)).val = _
      rw [e.commutes]
      change algebraMap k Ω (algebraMap F k c) = _
      rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    rw [show (⟨algebraMap F M c,F⟮u,h⟯.algebraMap_mem c⟩ : F⟮u,h⟯) = algebraMap F F⟮u,h⟯ c from rfl,eq]
    exact ⟨hj _,H.algebraMap_mem _⟩
  | add x y hx hy hx' hy' =>
    change Reduces V (i (⟨x,hx⟩ + ⟨y,hy⟩)) _ ∧ i (⟨x,hx⟩ + ⟨y,hy⟩) ∈ H
    rw [map_add,map_add]
    exact ⟨hx'.1.add hy'.1,H.add_mem hx'.2 hy'.2⟩
  | inv x hx hx' =>
    change Reduces V (i (⟨x,hx⟩ : F⟮u,h⟯)⁻¹) _ ∧ i (⟨x,hx⟩ : F⟮u,h⟯)⁻¹ ∈ H
    rw [map_inv₀,map_inv₀]
    refine ⟨?_,H.inv_mem hx'.2⟩
    by_cases h0 : x = 0
    · subst x
      change Reduces V (i 0)⁻¹ (j 0)⁻¹
      rw [map_zero,map_zero,inv_zero,inv_zero]
      exact Reduces.zero V
    exact hx'.1.inv ((map_ne_zero _).mpr h0)
  | mul x y hx hy hx' hy' =>
    change Reduces V (i (⟨x,hx⟩ * ⟨y,hy⟩)) _ ∧ i (⟨x,hx⟩ * ⟨y,hy⟩) ∈ H
    rw [map_mul,map_mul]
    exact ⟨hx'.1.mul hy'.1,H.mul_mem hx'.2 hy'.2⟩

end Septic.Places
