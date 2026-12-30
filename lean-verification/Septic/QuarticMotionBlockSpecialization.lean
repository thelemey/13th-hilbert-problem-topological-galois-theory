import Septic.QuarticMotionLemmaFive
import Septic.QuarticMotionBlockTransfer

/-! Записка 62. §§6,8. Специализация на поле нормированных отношений. -/
namespace Septic.QuarticMotion
open Equiv Finset Module
open scoped Classical
variable {M : Type} [Field M] {q y : Label → M} {i j : Label}
variable {k : Type} [Field k] [Algebra k M]

open Motions IntermediateField
variable {N : Type} [Field N] [Algebra k N] [CharZero M] [CharZero N]

omit [CharZero M] in
theorem four_map {F : Type} [Field F] {t : Label → F} (f : F →+* M) :
    (univ.image (f ∘ t)).card = (univ.image t).card := by
  rw [← image_image,card_image_of_injective _ f.injective]

omit [CharZero M] in
theorem big_affine {π : (Label → M) →ₗ[M] (Label → M)} {z : Label → M} {e : M}
    (hp : π 1 = 0) (he : e ≠ 0) (hh : ∀ l, z l - z 0 = e * y l)
    (h : Big k (π y)) : Big k (π z) := by
  have ht : z - z 0 • (1 : Label → M) = e • y := by
    funext l
    simpa using hh l
  have hw := congrArg π ht
  rw [map_sub,map_smul,hp,smul_zero,sub_zero,map_smul] at hw
  rw [hw]
  exact h.scale he

theorem block_specialization (hg : Realizes k y) (hy : Function.Injective y)
    (ht : 2 ≤ affRank k y 0 1) {C : IntermediateField k M}
    (ρ : C →ₐ[k] N) {t : Label → k} {a : Label → C} {z : Label → N} {e : N}
    (ha : C.val ∘ a = normed y 0 1) (he : e ≠ 0)
    (hh : ∀ l, z l - z 0 = e * ρ (a l))
    (hc : (univ.image (algebraMap k N ∘ t)).card = 4) :
    Big k (outerPart (algebraMap k N ∘ t) z) ∧ Big k (innerPart (algebraMap k N ∘ t) z) := by
  have hc' : (univ.image (C.val ∘ (algebraMap k C ∘ t))).card = 4 := by
    rw [four_map] at hc
    exact (four_map (t:=t) (algebraMap k M)).trans hc
  obtain ⟨ho,hi⟩ := lemma_five hg hy ht hc'
  have hn := hy.ne (by decide : (1:Label) ≠ 0)
  have hl := (big_blocks_iff C.val (algebraMap k C ∘ t) a).mp
    (by rw [ha];exact ⟨big_normalized (outer_one _) hn ho,big_normalized (inner_one _) hn hi⟩)
  have hr := (big_blocks_iff ρ (algebraMap k C ∘ t) a).mpr hl
  have ht' : ρ ∘ (algebraMap k C ∘ t) = algebraMap k N ∘ t :=
    funext fun l => ρ.commutes (t l)
  rw [ht'] at hr
  exact ⟨big_affine (outer_one _) he hh hr.1,big_affine (inner_one _) he hh hr.2⟩

end Septic.QuarticMotion
