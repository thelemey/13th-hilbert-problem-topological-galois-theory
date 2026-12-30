import Septic.MotionsMeetSharp

/-! Записка 61. §6. Усиление для произвольной постоянной плоскости. Старший коэффициент задаёт изоморфизм пространства решений с полем. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
open Module Finset IntermediateField
variable {d r : ℕ} {T : Fin (r+1) → Fin n → k} {v : Fin (r+1) → M}

noncomputable def sectionCoefficient (d : ℕ) (x : Fin n → M) (T : Fin (r+1) → Fin n → k) :
    LinearMap.ker (incidence d x T) →ₗ[M] M where
  toFun w := w.val.1.val.coeff d
  map_add' _ _ := coeff_add _ _ _
  map_smul' _ _ := coeff_smul _ _ _

namespace Family
variable [CharZero M] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hT : IndependentClasses T) (hd : d+r+1 = n) (hr : r < m)
include h hi hx hT hd hr

theorem leading_injective : Function.Injective (sectionCoefficient d x T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  let P := w.val.1.val
  let v := w.val.2
  have he (i : Fin n) : eval (x i) P = combination T v i :=
    sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp w.property) i)
  have hc : P.coeff d = 0 := hw
  have hl : P.natDegree ≤ d := by
    by_cases hz : P = 0
    · rw [hz,natDegree_zero];exact Nat.zero_le _
    have ht : P ∈ degreeLT M (d+1) := w.val.1.property
    rw [mem_degreeLT,degree_eq_natDegree hz,Nat.cast_lt] at ht
    omega
  have hv : v = 0 := by
    by_contra hn
    have hp : 0 < P.natDegree := by
      by_contra! h'
      apply hn
      apply hT.extend (P.coeff 0)
      intro i
      rw [← he]
      exact (congrArg (eval (x i)) (eq_C_of_natDegree_eq_zero
        (Nat.eq_zero_of_le_zero h'))).trans eval_C
    have ht := (h.every_intersection hi hx hd hr hp hl hn (T:=T) (a:=0)
      (fun l => (he l).trans (add_zero _).symm)).1
    rw [← ht,coeff_natDegree,leadingCoeff_eq_zero] at hc
    exact ne_zero_of_natDegree_gt hp hc
  have hp : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    · intro i
      rw [he,hv];simp [combination]
    rw [Fintype.card_fin];omega
  exact Subtype.ext (Prod.ext (Subtype.ext hp) hv)

theorem leading_bijective : Function.Bijective (sectionCoefficient d x T) := by
  have hj := h.leading_injective hi hx hT hd hr
  obtain ⟨w,hn,he⟩ := incidence_kernel x T hd
  let u : LinearMap.ker (incidence d x T) := ⟨w,he⟩
  have hu : sectionCoefficient d x T u ≠ 0 := fun hh =>
    hn (congrArg Subtype.val (hj (hh.trans (map_zero _).symm)))
  refine ⟨hj,fun a => ⟨(a / sectionCoefficient d x T u) • u,?_⟩⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hu]

end Family

end Septic.Motions
