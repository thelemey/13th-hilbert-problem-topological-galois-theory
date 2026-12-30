import Septic.QuarticMotionDiagonal
import Septic.QuarticMotionCubic
import Septic.QuarticMotionEight

/-! Записка 62. §§5–6. Линейный изоморфизм (8) с учётом общей константы. -/
namespace Septic.QuarticMotion
open Finset Module
open scoped Classical
variable {M : Type} [Field M] {q y d : Label → M} {i j : Label}
open Polynomial
variable {U W Z : M} {f : M → M} {p : Fin 3 → M}

variable [CharZero M]

noncomputable def variations (q : Label → M) (P : M[X]) :
    (Tangent q × ((Fin 3 → M) × M)) →ₗ[M] (Label → M) :=
  ((Tangent q).subtype.comp (diagonal q (fun z => eval z (derivative P)))).comp
      (LinearMap.fst M _ _) +
    ((repeatBlocks q).comp (cubicValues q)).comp (LinearMap.snd M _ _)

theorem variations_value (q : Label → M) (P : M[X]) (d : Tangent q) (p : Fin 3 → M)
    (a : M) (i : Label) :
    variations q P (d,p,a) i = eval (q i) (derivative P) * d.val i + cubic p (q i) + a := by
  change d.val i * eval (q i) (derivative P) + (cubic p (q i) + a) = _
  ring

theorem variations_bijective {P : M[X]} (he : P = factor q - C U)
    (hc : (univ.image q).card = 4) : Function.Bijective (variations q P) := by
  have hs : Function.Surjective (variations q P) := by
    intro y
    obtain ⟨d,hd⟩ := (slope_bijective he).2
      ⟨innerPart q y,tangent_iff.mpr (inner_balanced q y)⟩
    obtain ⟨p,hp⟩ := (cubic_bijective hc).2 (means q y)
    refine ⟨(d,p),?_⟩
    change (diagonal q (fun z => eval z (derivative P)) d).val +
      repeatBlocks q (cubicValues q p) = y
    rw [hd,hp]
    exact split_apply q y
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hs,hs⟩
  rw [finrank_prod,inner_dimension hc,finrank_prod,finrank_pi,finrank_self,finrank_pi,
    Fintype.card_fin,Fintype.card_fin]

noncomputable def variationIso {P : M[X]} (he : P = factor q - C U)
    (hc : (univ.image q).card = 4) :
    (Tangent q × ((Fin 3 → M) × M)) ≃ₗ[M] (Label → M) :=
  LinearEquiv.ofBijective _ (variations_bijective he hc)

end Septic.QuarticMotion
