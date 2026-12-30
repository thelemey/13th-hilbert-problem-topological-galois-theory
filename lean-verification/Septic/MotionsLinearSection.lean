import Septic.MotionsNormalize
import Septic.MotionsQuotient

/-! Записка 61. §6. Постоянная проективная плоскость и уравнение пересечения с образом подстановок. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
open Module Finset IntermediateField
variable {d r : ℕ} {T : Fin (r+1) → Fin n → k} {v : Fin (r+1) → M}

def IndependentClasses (T : Fin (r+1) → Fin n → k) : Prop :=
  ∀ (c : Fin (r+1) → k) (t : k), (∀ i, ∑ j, T j i * c j = t) → c = 0

noncomputable def combination (T : Fin (r+1) → Fin n → k) (v : Fin (r+1) → M)
    (i : Fin n) : M := ∑ j, T j i • v j

theorem IndependentClasses.extend (h : IndependentClasses T) (t : M)
    (he : ∀ i, combination T v i = t) : v = 0 := by
  let B := Basis.ofVectorSpace k M
  have hh (e : M →ₗ[k] k) : e ∘ v = 0 := by
    apply h _ (e t)
    intro i
    have hu := congrArg e (he i)
    simp only [combination,map_sum,map_smul,smul_eq_mul] at hu
    exact hu
  funext j
  apply B.repr.injective
  ext i
  rw [Pi.zero_apply,map_zero,Finsupp.zero_apply]
  exact congrFun (hh (B.coord i)) j

noncomputable def incidence (d : ℕ) (x : Fin n → M) (T : Fin (r+1) → Fin n → k) :
    (degreeLT M (d+1) × (Fin (r+1) → M)) →ₗ[M] (Fin n → M) where
  toFun w i := eval (x i) w.1.val - combination T w.2 i
  map_add' u v := by
    funext i
    simp only [combination,Prod.fst_add,Prod.snd_add,Submodule.coe_add,eval_add,Pi.add_apply,
      smul_add,sum_add_distrib]
    abel
  map_smul' c w := by
    funext i
    simp only [combination,Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,
      RingHom.id_apply,Pi.smul_apply,eval_smul,smul_sub,Finset.smul_sum]
    congr 1
    exact sum_congr rfl fun j _ => smul_comm _ _ _

theorem incidence_kernel (x : Fin n → M) (T : Fin (r+1) → Fin n → k) (hd : d+r+1 = n) :
    ∃ w ≠ 0, incidence d x T w = 0 := by
  let e := degreeLTEquiv M (d+1)
  letI : FiniteDimensional M (degreeLT M (d+1)) := FiniteDimensional.of_injective _ e.injective
  by_contra! h
  have hi : Function.Injective (incidence d x T) :=
    (injective_iff_map_eq_zero _).mpr (fun w hw => Classical.byContradiction fun hn => h w hn hw)
  have he := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_prod,e.finrank_eq,finrank_pi,finrank_pi,finrank_pi,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at he
  omega

end Septic.Motions
