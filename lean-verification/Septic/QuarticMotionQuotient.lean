import Septic.QuarticMotionJacobianIso

/-! Записка 62. §5. Обратимость формулы (8) в факторе по постоянным семёркам. -/
namespace Septic.QuarticMotion
open Finset Module
open scoped Classical
variable {M : Type} [Field M] {q y d : Label → M} {i j : Label}
open Polynomial
variable {U W Z : M} {f : M → M} {p : Fin 3 → M}

variable [CharZero M] {P : M[X]}

noncomputable abbrev Center (M : Type) [Field M] :=
  LinearMap.ker (LinearMap.proj (R:=M) (φ:=fun _ : Label => M) 0)

noncomputable def centerMap (M : Type) [Field M] : (Label → M) →ₗ[M] Center M where
  toFun y := ⟨fun i => y i - y 0,LinearMap.mem_ker.mpr (sub_self _)⟩
  map_add' x y := by ext i;exact add_sub_add_comm _ _ _ _
  map_smul' a x := by ext i;exact (mul_sub a (x i) (x 0)).symm

noncomputable def variationClass (q : Label → M) (P : M[X]) :
    (Tangent q × (Fin 3 → M)) →ₗ[M] Center M :=
  ((centerMap M).comp (variations q P)).comp
    ((LinearMap.fst M _ _).prod ((LinearMap.snd M _ _).prod 0))

theorem variation_eq_constant (he : P = factor q - C U) (hc : (univ.image q).card = 4)
    {w : M} {d : Tangent q} (h : ∀ i, variations q P (d,p,0) i = w) :
    d = 0 ∧ p = 0 ∧ w = 0 := by
  have hh : variations q P (d,p,0) = variations q P (0,0,w) := by
    funext i
    rw [h,variations_value]
    simp [cubic]
  simpa only [Prod.mk.injEq,eq_comm (a:=(0:M)),and_assoc] using (variations_bijective he hc).1 hh

theorem variation_class_bijective (he : P = factor q - C U) (hc : (univ.image q).card = 4) :
    Function.Bijective (variationClass q P) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨d,p⟩ h
    have hh (i : Label) : variations q P (d,p,0) i - variations q P (d,p,0) 0 = 0 :=
      congrFun (congrArg Subtype.val h) i
    obtain ⟨rfl,rfl,_⟩ := variation_eq_constant he hc (fun i => sub_eq_zero.mp (hh i))
    rfl
  intro y
  obtain ⟨⟨d,p,w⟩,h⟩ := (variations_bijective he hc).2 y.val
  refine ⟨(d,p),Subtype.ext ?_⟩
  funext i
  have hz : y.val 0 = 0 := LinearMap.mem_ker.mp y.property
  change variations q P (d,p,0) i - variations q P (d,p,0) 0 = y.val i
  rw [← h] at hz ⊢
  simp only [variations_value] at hz ⊢
  linear_combination -hz

end Septic.QuarticMotion
