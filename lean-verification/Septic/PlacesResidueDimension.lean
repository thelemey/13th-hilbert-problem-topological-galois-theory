import Septic.PlacesResidueDrop
import Septic.PlacesResidueFull

/-! Записка 59. §5. Оценка снизу для степени трансцендентности вычетов ограничения. -/
namespace Septic.Places
open HasseWitt IsLocalRing Cardinal
open scoped Classical
variable {F k K M Ω : Type} [Field F] [Field k] [Field K] [Field M] [Field Ω]
    [Algebra F k] [Algebra F M] [Algebra k K] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower k K Ω] [Algebra M Ω] [Algebra F Ω]
    [IsScalarTower F M Ω] [IsScalarTower F k Ω] {V : ValuationSubring Ω}

theorem dimension_towers {R A D : Type} [Field R] [Field A] [Field D]
    [Algebra F R] [Algebra F A] [Algebra F D] [Algebra R A] [Algebra A D]
    [IsScalarTower F R A] [IsScalarTower F A D] [Algebra.IsAlgebraic A D]
    (e : k →ₐ[F] R) (he : Function.Surjective e) (f : M →ₐ[F] D) :
    Algebra.trdeg F M ≤ Algebra.trdeg F k + Algebra.trdeg R A := by
  have hl := trdeg_le_of_injective f f.injective
  rw [← trdeg_add_eq F A (A:=D),trdeg_eq_zero (R:=A),
    add_zero,← trdeg_add_eq F R (A:=A)] at hl
  exact hl.trans (add_le_add (trdeg_le_of_surjective e he) le_rfl)

set_option maxHeartbeats 600000 in
theorem residue_dimension [Algebra.IsAlgebraic K Ω] (h : Over k (restrictPlace K V))
    (j : M →+* Resid V) (hj : ∀ a, Reduces V (algebraMap M Ω a) (j a)) :
    Algebra.trdeg F M ≤ Algebra.trdeg F k +
      Algebra.trdeg (residueOf k (restrictPlace K V)) (Resid (restrictPlace K V)) := by
  let W := restrictPlace K V
  let R := residueOf k W
  let i := (algebraMap k K).codRestrict W.toSubring h
  let r := (IsLocalRing.residue W).comp i
  have hr (a : k) : Reduces W (algebraMap k K a) (r a) := ⟨i a,rfl,rfl⟩
  let q := r.codRestrict R.toSubring
    (fun a => show ∃ b, Reduces W (algebraMap k K b) (r a) from ⟨a,hr a⟩)
  letI : Algebra F R := (q.comp (algebraMap F k)).toAlgebra
  let e : k →ₐ[F] R := ⟨q,fun _ => rfl⟩
  have hs : Function.Surjective e := by
    rintro ⟨b,a,ha⟩
    exact ⟨a,Subtype.ext ((hr a).unique ha)⟩
  obtain ⟨u,hu⟩ := restrict_residue K V
  letI : Algebra (Resid W) (Resid V) := u.toAlgebra
  letI : Algebra.IsAlgebraic (Resid W) (Resid V) := ⟨fun b => by
    obtain ⟨z,hz⟩ := residue_surjective (R:=V) b
    exact hu.base.algebraic (show Reduces V z.val b from ⟨z,rfl,hz⟩)
      (Algebra.IsAlgebraic.isAlgebraic z.val)⟩
  letI : Algebra F (Resid W) := (r.comp (algebraMap F k)).toAlgebra
  letI : IsScalarTower F R (Resid W) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra F (Resid V) := (u.comp (algebraMap F (Resid W))).toAlgebra
  letI : IsScalarTower F (Resid W) (Resid V) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hh (a : F) : j (algebraMap F M a) = algebraMap F (Resid V) a := by
    have hc := hj (algebraMap F M a)
    have hd := hu.map (hr (algebraMap F k a))
    rw [← IsScalarTower.algebraMap_apply F M Ω] at hc
    rw [← IsScalarTower.algebraMap_apply k K Ω,← IsScalarTower.algebraMap_apply F k Ω] at hd
    exact hc.unique hd
  let f : M →ₐ[F] Resid V := ⟨j,hh⟩
  exact dimension_towers (A:=Resid W) e hs f

end Septic.Places
