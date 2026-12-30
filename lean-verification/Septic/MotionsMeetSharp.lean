import Septic.MotionsMeet
import Septic.MotionsTheoremOne

/-! Записка 61. §6. Любая точка пересечения имеет точную степень и точный аффинный ранг. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
open Module Finset IntermediateField
variable {d r : ℕ} {T : Fin (r+1) → Fin n → k} {v : Fin (r+1) → M}

theorem scale_combination (T : Fin (r+1) → Fin n → k) (v : Fin (r+1) → M)
    (a : M) (l : Fin n) : combination T (fun j => v j / a) l = combination T v l / a := by
  simp only [combination,Algebra.smul_def,div_eq_mul_inv,Finset.sum_mul,mul_assoc]

theorem section_rank {i j : Fin n} {a : M} (hv : v ≠ 0)
    (he : ∀ l, values x P l = combination T v l + a) :
    affRank k (values x P) i j ≤ r := by
  obtain ⟨l,hl⟩ : ∃ l, v l ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let u := fun t => v t / v l
  have hu : u l = 1 := div_self hl
  have hh : normed (values x P) i j = normed (combination T u) i j := by
    funext t
    simp only [normed,he,u,scale_combination,add_sub_add_right_eq_sub,
      ← sub_div,div_div_div_cancel_right₀ hl]
  unfold affRank
  rw [hh]
  exact (aff_le k _ i j).trans (combination_rank T hu)

theorem Family.every_intersection [CharZero M] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hd : d+r+1 = n) (hr : r < m) (hp : 0 < P.natDegree) (hl : P.natDegree ≤ d)
    {a : M} (hv : v ≠ 0) (he : ∀ l, values x P l = combination T v l + a) :
    P.natDegree = d ∧ ∀ i j, values x P j ≠ values x P i → affRank k (values x P) i j = r := by
  have hh (i j) (hj : values x P j ≠ values x P i) :
      P.natDegree = d ∧ affRank k (values x P) i j = r := by
    have hu := section_rank (i:=i) (j:=j) hv he
    have ht := (h.theorem_one hi hx hp hj).1
    omega
  let i : Fin n := ⟨0,h.pos.trans h.lt⟩
  obtain ⟨j,hj⟩ := two_values hi hp (by omega) i
  exact ⟨(hh i j hj).1,fun u t ht => (hh u t ht).2⟩

theorem Family.any_plane [CharZero M] (h : Family k n m f)
    (hi : Function.Injective x) (hx : ∀ i, eval (x i) f = 0)
    (hT : IndependentClasses T) (hd : d+r+1 = n) (hr : r < m) :
    ∃ (P : M[X]) (v : Fin (r+1) → M), 0 < P.natDegree ∧ P.natDegree = d ∧
      v ≠ 0 ∧ values x P = combination T v ∧
      ∀ i j, values x P j ≠ values x P i → affRank k (values x P) i j = r := by
  obtain ⟨P,v,hp,hl,hv,he⟩ := meet hi hT hd
  obtain ⟨heq,hrk⟩ := h.every_intersection hi hx hd hr hp hl hv (T:=T) (a:=0)
    (fun l => (congrFun he l).trans (add_zero _).symm)
  exact ⟨P,v,hp,heq,hv,he,hrk⟩

end Septic.Motions
