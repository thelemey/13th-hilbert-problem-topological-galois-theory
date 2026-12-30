import Mathlib.RingTheory.Etale.Basic
import Septic.TorusSigns

/-! Записка 57. §2. Явный единственный подъём обратимого квадратного корня через идеал с нулевым квадратом. -/
namespace Septic.Torus
variable {R : Type} [CommRing R] {I : Ideal R} {a : R} {t : R ⧸ I}

theorem unique_square (hI : I^2 = ⊥) (h₂ : IsUnit (2:R)) (ht : IsUnit t)
    {z y : R} (hz : Ideal.Quotient.mk I z = t) (hy : Ideal.Quotient.mk I y = t)
    (he : z^2 = y^2) : z = y := by
  have hn : IsNilpotent I := ⟨2,hI⟩
  have hu : IsUnit (z+y) := by
    apply (IsNilpotent.isUnit_quotient_mk_iff hn).mp
    rw [map_add,hz,hy,← two_mul,← map_ofNat (Ideal.Quotient.mk I) 2]
    exact (h₂.map _).mul ht
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  linear_combination v * he - (z-y)*hv

theorem lift_square (hI : I^2 = ⊥) (h₂ : IsUnit (2:R)) (ht : IsUnit t)
    (ha : t^2 = Ideal.Quotient.mk I a) :
    ∃! y, Ideal.Quotient.mk I y = t ∧ y^2 = a := by
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective t
  have hn : IsNilpotent I := ⟨2,hI⟩
  have hu : IsUnit z := (IsNilpotent.isUnit_quotient_mk_iff hn).mp (hz.symm ▸ ht)
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (h₂.mul hu)
  have he : Ideal.Quotient.mk I (a-z^2) = 0 := by
    rw [map_sub,map_pow,hz,ha,sub_self]
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp he
  have hh : (a-z^2)^2 = 0 := by
    have hh := Ideal.pow_mem_pow hm 2
    rwa [hI,Ideal.mem_bot] at hh
  let y := z+(a-z^2)*v
  have hy : Ideal.Quotient.mk I y = t := by
    unfold y
    rw [map_add,map_mul,hz,he,zero_mul,add_zero]
  have hs : y^2 = a := by
    unfold y
    linear_combination (a-z^2)*hv + v^2*hh
  exact ⟨y,⟨hy,hs⟩,fun w hw => unique_square hI h₂ ht hw.1 hy (hw.2.trans hs.symm)⟩

end Septic.Torus
