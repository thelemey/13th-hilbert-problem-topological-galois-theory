import Septic.SixIndependent

/-! Записка 43, лемма 4. Существование столбца b над D
вместе с линейной независимостью на исходных данных. -/
namespace Septic
open IntermediateField

variable {k M Ω : Type} [Field k] [Field M] [Field Ω] [Algebra k M] [Algebra M Ω]
    [Algebra k Ω] [IsScalarTower k M Ω] [IsAlgClosed k] [CharZero Ω]
    {D : IntermediateField k M} {t : Label → M} {l : Label → Ω}

theorem six_on_curve (hd : Algebra.trdeg k D = 1) (ht : ∀ i, t i ∈ D)
    (hi : Function.Injective t) (r : Realizes k t) (hs : SeparateSigns M l) :
    let T := algebraMap M Ω ∘ t
    ∃ (b : Label → M) (d : Derivation k Ω Ω), (∀ i, b i ∈ D) ∧
      (∀ i, d (T i) = algebraMap M Ω (b i)) ∧ d (normalized T 3) ≠ 0 ∧
      LinearIndependent Ω ![(1 : Label → Ω),T,T^2,algebraMap M Ω ∘ b,l,T*l] := by
  intro T
  let j := IsScalarTower.toAlgHom k M Ω
  have hn : Transcendental k (normalized T 3) := by
    intro he
    have hh := mem_algebraicClosure_iff.mpr he
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k Ω)] at hh
    exact normalized_image_outside r hi j hh
  obtain ⟨d,hd'⟩ := coordinates_of_independent
    (algebraicIndependent_iff_transcendental.mpr hn)
  have he : d 0 (normalized T 3) = 1 := by simpa using hd' 0 0
  obtain ⟨b,hb,hb'⟩ := mapped_velocities hd ht j
  obtain ⟨m,hm⟩ := hb' (d 0)
  have hm' : m ≠ 0 := by
    intro hz
    have hv : QuadraticVelocity (d 0) T := by
      refine ⟨0,0,0,fun i => ?_⟩
      change d 0 (j (t i)) = _
      rw [hm,hz,zero_mul,zero_mul,zero_mul,add_zero,add_zero]
    exact one_ne_zero (he.symm.trans (normalized_of_velocity (d 0) hv 3))
  let δ := m⁻¹ • d 0
  have hδ (i) : δ (T i) = algebraMap M Ω (b i) := by
    change m⁻¹ * d 0 (j (t i)) = j (b i)
    rw [hm,inv_mul_cancel_left₀ hm']
  have hz : δ (normalized T 3) ≠ 0 := by
    change m⁻¹ * d 0 (normalized T 3) ≠ 0
    rw [he,mul_one]
    exact inv_ne_zero hm'
  exact ⟨b,δ,hb,hδ,hz,six_independent hs hi δ hδ hz⟩

end Septic
