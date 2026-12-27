import Septic.RatioClasses

/-! Записка 43, §6. В одном блоке поле отношений имеет степень
64. Для двух блоков степень композита над M равна 4096. -/
namespace Septic
open Module IntermediateField

variable {ι κ F N : Type} [Field F] [Field N] [Algebra F N] {a : ι → F} {x : ι → N}

theorem ratio_equations (u : κ ↪ ι) (b : κ → ι)
    (hx : ∀ i, x i ^ 2 = algebraMap F N (a i)) (j : κ) :
    (x (u j)/x (b j)) ^ 2 = algebraMap F N (a (u j)/a (b j)) := by
  rw [div_pow,hx,hx,map_div₀]

theorem ratio_degree [CharZero F] [Fintype κ] (h : IndependentSquares a)
    (hx : ∀ i, x i ^ 2 = algebraMap F N (a i)) (u : κ ↪ ι)
    (b : κ → ι) (hd : ∀ i j, b j ≠ u i) :
    finrank F (adjoin F (Set.range (fun j => x (u j)/x (b j)))) = 2^Fintype.card κ :=
  radical_degree (h.ratios u b hd) (ratio_equations u b hx)

def sixRatios (x : Label → N) (j : Fin 6) := x j.succ / x 0

theorem six_degree [CharZero F] {v : Label → F} {y : Label → N}
    (h : IndependentSquares v) (hy : ∀ i, y i ^ 2 = algebraMap F N (v i)) :
    finrank F (adjoin F (Set.range (sixRatios y))) = 64 := by
  exact ratio_degree h hy (Fin.succEmb 6) (fun _ => 0)
    (fun i _ => (Fin.succ_ne_zero i).symm)

theorem twelve_degree [CharZero F] {v w : Label → F} {y z : Label → N}
    (h : IndependentSquares (Sum.elim v w)) (hy : ∀ i, y i ^ 2 = algebraMap F N (v i))
    (hz : ∀ i, z i ^ 2 = algebraMap F N (w i)) :
    finrank F (adjoin F (Set.range (Sum.elim (sixRatios y) (sixRatios z)))) = 64^2 := by
  let u := (Fin.succEmb 6).sumMap (Fin.succEmb 6)
  let b : Fin 6 ⊕ Fin 6 → Label ⊕ Label := Sum.elim (fun _ => .inl 0) (fun _ => .inr 0)
  have he (i j) : b j ≠ u i := by
    cases i <;> cases j <;> simp [b,u,Ne.symm (Fin.succ_ne_zero _)]
  have hx (i) : Sum.elim y z i ^ 2 = algebraMap F N (Sum.elim v w i) := by
    cases i with
    | inl i => exact hy i
    | inr i => exact hz i
  have hh : Sum.elim (sixRatios y) (sixRatios z) =
      fun j => Sum.elim y z (u j) / Sum.elim y z (b j) := by
    ext j; cases j <;> rfl
  rw [hh,ratio_degree h hx u b he]
  norm_num

end Septic
