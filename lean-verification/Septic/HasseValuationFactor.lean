import Septic.Reduction
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Записка 55. §6. Продолжение специализации на поле. В целевой области сохраняются все неравенства между вычетами. -/
namespace Septic.HasseWitt
open IsLocalRing
variable {A B M : Type} [CommRing A] [CommRing B] [IsDomain B] [Field M]

theorem factor_place (g : A →+* M) (hg : Function.Injective g)
    (e : A →+* B) (he : Function.Surjective e) :
    ∃ (V : ValuationSubring M) (j : B →+* Resid V), Function.Injective j ∧
      ∀ a, Reduces V (g a) (j (e a)) := by
  let I := RingHom.ker e
  letI : I.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime I
  let i := algebraMap A L
  have hu (z : I.primeCompl) : IsUnit (g z) := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hh : z.val = 0 := hg (hz.trans (map_zero g).symm)
    exact Ideal.mem_primeCompl_iff.mp z.property (hh.symm ▸ I.zero_mem)
  let f : L →+* M := IsLocalization.lift hu
  obtain ⟨V,hV,hlocal⟩ := exists_factor_valuationRing f
  let w : L →+* V := f.codRestrict V.toSubring hV
  let q := ((residue V).comp w).comp i
  have hk (a : A) : q a = 0 ↔ a ∈ I := by
    change residue V (w (i a)) = 0 ↔ _
    rw [residue_eq_zero_iff,← IsLocalization.AtPrime.to_map_mem_maximal_iff L I a]
    exact ⟨fun h h' => h (h'.map w),fun h h' => h (IsLocalHom.map_nonunit (f:=w) _ h')⟩
  let j := RingHom.liftOfSurjective e he
    (⟨q,fun a ha => (hk a).mpr ha⟩ : {r // RingHom.ker e ≤ RingHom.ker r})
  have hj (a : A) : j (e a) = q a := by
    simp [j,RingHom.liftOfRightInverse_comp_apply]
  refine ⟨V,j,?_,fun a => ⟨w (i a),IsLocalization.lift_eq hu a,(hj a).symm⟩⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro b
  obtain ⟨a,rfl⟩ := he b
  rw [hj]
  exact (hk a).mp

end Septic.HasseWitt
