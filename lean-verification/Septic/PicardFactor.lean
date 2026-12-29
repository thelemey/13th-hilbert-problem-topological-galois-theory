import Septic.PicardMaps

/-! Записка 49, §7. Выделение подгруппы классов нижней кривой с точностью до умножения на степень. -/
namespace Septic.Pic
open Finset IntermediateField Module
open scoped Classical IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {v : Valuation M ℤᵐ⁰} {S T : Finset (Valuation M ℤᵐ⁰)} {f : Valuation M ℤᵐ⁰ → ℤ}
    {K : Type} [Field K] [Algebra F K]
    {w : Valuation K ℤᵐ⁰}
    [CharZero M] [CharZero K] [IsAlgClosed F]

def Factor (A B : Type) [AddCommGroup A] [AddCommGroup B] : Prop :=
  ∃ (d : ℕ) (_ : 0 < d) (i : A →+ B) (p : B →+ A), ∀ z, p (i z) = d • z

omit [CharZero K] in
theorem finite_curve_extension [Algebra M K] [IsScalarTower F M K]
    (h : CurveField F M) (hK : CurveField F K) : FiniteDimensional M K := by
  obtain ⟨d,hd⟩ := h.derivation
  obtain ⟨x,hx,_⟩ := moving_transcendental hd
  let j := IsScalarTower.toAlgHom F M K
  have hx' : Transcendental F (algebraMap M K x) := fun h =>
    hx ((isAlgebraic_algHom_iff j j.injective).mp h)
  letI := finite_parameter hK.fg hK.trdeg hx'
  have hp := finrank_pos (R := F⟮algebraMap M K x⟯) (M := K)
  rw [parameter_degree_mul] at hp
  exact finite_of_finrank_pos (Nat.pos_of_mul_pos_left hp)

theorem picard_factor (h : CurveField F M) (hK : CurveField F K) (j : M →ₐ[F] K) :
    Factor (Pic0 F M) (Pic0 F K) := by
  letI : Algebra M K := j.toRingHom.toAlgebra
  letI : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  letI := finite_curve_extension h hK
  obtain ⟨c⟩ := cover_exists h hK
  exact ⟨finrank M K,finrank_pos,c.pull,c.push hK,c.push_pull hK⟩

theorem factor_complement {A B : Type} [AddCommGroup A] [AddCommGroup B] (h : Factor A B) :
    ∃ (d : ℕ) (_ : 0 < d) (H : AddSubgroup B)
      (i : A × H →+ B) (p : B →+ A × H),
      (∀ z, p (i z) = d • z) ∧ (∀ b, i (p b) = d • b) := by
  obtain ⟨d,hd,i,p,he⟩ := h
  let H := p.ker
  let f : B →+ B := d • AddMonoidHom.id B - i.comp p
  have hf (b : B) : f b = d • b - i (p b) := rfl
  have hh (b) : f b ∈ H := by change p (f b) = 0; rw [hf,map_sub,map_nsmul,he,sub_self]
  let g := f.codRestrict H hh
  refine ⟨d,hd,H,i.coprod H.subtype,p.prod g,?_,?_⟩
  · rintro ⟨a,b⟩
    have hz : p b.val = 0 := b.property
    apply Prod.ext
    · change p (i a + b.val) = d • a
      rw [map_add,he,hz,add_zero]
    apply Subtype.ext
    change f (i a + b.val) = d • b.val
    rw [hf,smul_add,map_add,he,hz,add_zero,map_nsmul,add_sub_cancel_left]
  intro b
  change i (p b) + f b = d • b
  rw [hf,add_sub_cancel]

end Septic.Pic
