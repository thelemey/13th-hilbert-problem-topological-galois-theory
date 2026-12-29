import Septic.FixedTrace
import Septic.LiftedTransport

/-! Записка 49, §7. Сравнение двух переносов следа.
Их разность фиксируют подъёмы сдвигов на все 2-примарные точки,
что вынуждает её быть постоянной. -/
namespace Septic.Deformation
open WeierstrassCurve Affine Quarter IntermediateField Cubic Twist
open scoped Classical IntermediateField
variable {F M : Type} [Field F] [Field M] [Algebra F M] [IsAlgClosed M]
    [CharZero F] [CharZero M] {p q : F} {P : Points (model p) M}

theorem central_trace (hd : Algebra.trdeg F M = 1) (hf : algebraicClosure F M = ⊥)
    (hp : p ≠ 0) (hp' : p ≠ 1728) (hP : Moves F P)
    (σ : M ≃+* M) (hσ : ∀ x : F, ∃ y : F, σ (algebraMap F M x) = algebraMap F M y)
    (e : Points (model p) M ≃+ Points (model p) M)
    (he : ∀ P, axis (e P) = (axis P).map σ)
    (ht : ∀ P, TwoPrimary P → e P = P)
    (ν : M →ₐ[F] M) (hν : Point.map ν P = e P)
    {Z : Points (model p) M} (hZ : OverPoint P Z)
    (hz : ∀ μ : M →ₐ[F] M, TwoPrimary (Point.map μ P-P) →
      δ (model p) M (Point.map μ Z) = δ (model p) M Z) :
    ¬ Moves F (Point.map ν Z-e Z) := by
  apply fixed_shifts hd hp hp' (e P)
  intro C hc
  have ha := hc.constant hd hf hp hp'
  have hb : Moves F (e P) := hν ▸ moves_map hf hP ν
  obtain ⟨τ,hτ⟩ := point_conjugacy hd hb (moves_add hd hf hb ha)
  obtain ⟨μ,hm⟩ := lift_transport hd hf hp hp' σ hσ e he ht τ
  have hu : Point.map μ P = P+C := by
    apply e.injective
    rw [← hm,hτ,map_add,ht C hc]
  have hw : TwoPrimary (Point.map μ P-P) := by rw [hu,add_sub_cancel_left]; exact hc
  have hv := hZ.shift hf μ ha hc hu (hz μ hw)
  have heq : Point.map τ (Point.map ν Z) = Point.map ν (Point.map μ Z) := by
    rw [Point.map_map,Point.map_map]
    apply hZ.compare hd hf hP
    rw [← Point.map_map,← Point.map_map,hu,map_add,fixes hf ha,hν,hτ]
  have hv' := fixes hf (hv.constant hd hf hp hp') ν
  rw [map_sub] at hv'
  have hw' := ht _ hv
  rw [map_sub] at hw'
  refine ⟨τ,hτ,?_⟩
  rw [map_sub,heq,hm]
  rw [sub_eq_iff_eq_add.mp (hv'.trans hw'.symm)]
  abel

end Septic.Deformation
