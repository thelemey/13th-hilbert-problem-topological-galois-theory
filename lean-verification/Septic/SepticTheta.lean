import Septic.SepticVelocity
import Septic.SepticShifts

/-! Записка 41, следствие леммы 4. Прямое доказательство
ненулевой формы исходной септики. Отсутствие сжатия на базе
не входит в гипотезы. -/
namespace Septic
open IntermediateField

variable {k M Ω : Type} [Field k] [Field M] [Field Ω] [Algebra k M] [Algebra k Ω]
    [CharZero M] [CharZero Ω]

theorem theta_zero_map (φ : M →ₐ[k] Ω) (y : Label → M) :
    theta k (φ ∘ y) = 0 ↔ theta k y = 0 := by
  have he : normalized (φ ∘ y) = φ ∘ normalized y := by
    funext j
    simp only [Function.comp_apply,normalized,cross,map_div₀,map_mul,map_sub]
  rw [theta,theta,he,Function.comp_assoc,wedge_zero_map]

variable [CharZero k] [IsAlgClosed Ω] {a b c : Ω} {x : Label → Ω}

theorem septic_theta_ne (h : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) : theta k x ≠ 0 := by
  have r : Realizes k x := by
    intro g
    obtain ⟨σ,_,hs⟩ := even_motion h hx ht g.property
    exact ⟨σ,hs⟩
  intro hz
  obtain ⟨d,hd,hv⟩ := (theta_velocity ht r hx.inj).mp hz
  have he := velocity_rigid d hx.inj hx.roots (show a ≠ 0 from h.ne_zero 0) hv
  exact hd (derivation_zero_of_basis (triple_basis h hx.roots hx.inj ht crossSlots) d
    (fun i => he (crossSlots i)))

theorem stage_theta_ne (h : AlgebraicIndependent k ![a,b,c]) (hx : RootLabels a b c x)
    (ht : Algebra.trdeg k Ω = 3) (E : IntermediateField k Ω) :
    theta k (stageValue (septicField k a b c x) E ∘ labelIn (orientedBase k a b c x) x) ≠ 0 := by
  let L := septicField k a b c x
  let φ := (stageField L E).val.restrictScalars k
  intro hz
  let y := stageValue L E ∘ labelIn (orientedBase k a b c x) x
  have he : φ ∘ y = x := rfl
  have hw := (theta_zero_map φ y).mpr hz
  rw [he] at hw
  exact septic_theta_ne h hx ht hw

end Septic
