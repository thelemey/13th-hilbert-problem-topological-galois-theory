import Septic.QuarticMotionDiskCoordinates

/-! Записка 62. §9. Поле вычетов порядка в начале формального трёхмерного диска. -/
namespace Septic.QuarticMotion
open MvPowerSeries Finset
open scoped Classical ENat
variable {k : Type} [Field k] {p q : ℕ} {f g : MvPowerSeries (Fin 3) k}

noncomputable abbrev diskPlace (k : Type) [Field k] : ValuationSubring (LocalFrac k) :=
  (plane_general k).localOrder

theorem disk_surjective (k : Type) [Field k] :
    Function.Surjective (plane_general k).onResidue := by
  let h := plane_general k
  let j := h.onResidue
  let R := MvPolynomial (Fin 2) k
  have hp (A : R) : ∃ t, j t = algebraMap R (RationalPlane k) A := by
    induction A using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨t,_,ht⟩ := h.residue_exists (SeriesValue.constant _ c)
      exact ⟨t,ht⟩
    | add f g hf hg =>
      obtain ⟨s,hs⟩ := hf
      obtain ⟨t,ht⟩ := hg
      exact ⟨s+t,by rw [map_add,map_add,hs,ht]⟩
    | mul_X f i hf =>
      obtain ⟨s,hs⟩ := hf
      obtain ⟨t,_,ht⟩ := h.residue_exists (disk_coordinate k i)
      exact ⟨s*t,by rw [map_mul,map_mul,hs,ht]⟩
  intro u
  obtain ⟨f,g,_,rfl⟩ := IsFractionRing.div_surjective (A:=R) u
  obtain ⟨s,hs⟩ := hp f
  obtain ⟨t,ht⟩ := hp g
  exact ⟨s/t,by change j (s/t) = _; rw [map_div₀,hs,ht]⟩

noncomputable def diskResidue (k : Type) [Field k] :
    Resid (diskPlace k) ≃+* RationalPlane k :=
  RingEquiv.ofBijective (plane_general k).onResidue
    ⟨(plane_general k).onResidue.injective,disk_surjective k⟩

noncomputable def diskConstants (k : Type) [Field k] : k →+* Resid (diskPlace k) :=
  (diskResidue k).symm.toRingHom.comp (algebraMap k (RationalPlane k))

theorem disk_constant (c : k) :
    Reduces (diskPlace k) (intoLocal k (C c)) (diskConstants k c) := by
  obtain ⟨t,ht,he⟩ := (plane_general k).residue_exists (SeriesValue.constant _ c)
  have hc : diskConstants k c = t := (diskResidue k).symm_apply_eq.mpr he.symm
  exact hc.symm ▸ ht

theorem disk_plane (i : Fin 2) :
    Reduces (diskPlace k) (intoLocal k (X i.succ) / intoLocal k (X 0))
      ((diskResidue k).symm
        (algebraMap (MvPolynomial (Fin 2) k) (RationalPlane k) (MvPolynomial.X i))) := by
  obtain ⟨t,ht,he⟩ := (plane_general k).residue_exists (disk_coordinate k i)
  rw [(diskResidue k).symm_apply_eq.mpr he.symm]
  exact ht

end Septic.QuarticMotion
