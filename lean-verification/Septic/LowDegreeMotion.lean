import Septic.GenusOnePoles
import Septic.SevenNormalizer

/-! Записка 50. Действие полной группы сдвигает каждую функцию степени два. -/
namespace Septic.Descent
open Finset Diagram
open scoped Classical
open IntermediateField Module
open scoped IntermediateField WithZero
variable {F M : Type} [Field F] [Field M] [Algebra F M]
    {x y : M} {v w : Valuation M ℤᵐ⁰}

theorem low_degree_motion [IsAlgClosed F] [CharZero M]
    (h : CurveField F M) (hv : CurvePlace F v) (hp : SinglePole F v 2 x)
    (ρ : A7 →* (M ≃ₐ[F] M)) (hi : Function.Injective ρ) :
    ∃ g, ρ g x ≠ x := by
  by_contra! hn
  let E := F⟮x⟯
  have he (g) (a : E) : ρ g a.val = a.val := by
    obtain ⟨y,hy⟩ := a
    change ρ g y = y
    induction hy using adjoin_induction with
    | mem z hz => rw [Set.mem_singleton_iff.mp hz,hn]
    | algebraMap a => exact (ρ g).commutes a
    | add z w _ _ hz hw => rw [map_add,hz,hw]
    | inv z _ hz => rw [map_inv₀,hz]
    | mul z w _ _ hz hw => rw [map_mul,hz,hw]
  let r (g : A7) : M →ₐ[E] M := ⟨(ρ g).toRingEquiv.toRingHom,he g⟩
  have hr : Function.Injective r := by
    intro g s hs
    exact hi (AlgEquiv.ext (fun u => DFunLike.congr_fun hs u))
  letI : FiniteDimensional E M := finite_parameter h.fg h.trdeg (hp.transcendental hv (by decide))
  have ha := (Fintype.card_le_of_injective r hr).trans AlgHom.card_le
  rw [← Nat.card_eq_fintype_card,order_A7,hp.degree hv (by decide) h] at ha
  contradiction

end Septic.Descent
