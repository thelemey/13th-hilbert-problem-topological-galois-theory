import Septic.CurveIndexMomentDerivatives

/-! Записка 04. §7 и записка 02, §2. Поперечность координатным сечениям и число компонент ветвления. -/
namespace Septic.CurveIndex
open Finset Equiv
open scoped Classical
variable {k : Type} [Field k] {m n : ℕ} {x : Fin n → k}

theorem transverse [CharZero k] (hx : ∀ j : Fin m, ∑ i, x i ^ (j.val+1) = 0)
    (hn : ∃ i, x i ≠ 0) (r : Fin n) (a : Fin m → k) (b : Fin n → k)
    (hb : ∀ i, i ≠ r → x i ≠ 0 → b i = 0)
    (he : ∀ i, (∑ j, gradients x m j i * a j) + b i = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨p,hp,hd⟩ := moment_jacobian hx hn r
  let A := Matrix.of fun i j : Fin m => gradients x m j (p i)
  have ha : a = 0 := by
    have hu : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
    apply Matrix.mulVec_injective_of_isUnit hu
    rw [Matrix.mulVec_zero]
    funext i
    have h := he (p i)
    rw [hb _ (hp i).1 (hp i).2,add_zero] at h
    exact h
  refine ⟨ha,funext fun i => ?_⟩
  simpa [ha] using he i

theorem zeros_bound [CharZero k] (hx : ∀ j : Fin m, ∑ i, x i ^ (j.val+1) = 0)
    (hn : ∃ i, x i ≠ 0) : (univ.filter fun i => x i = 0).card + m < n := by
  let S := univ.filter (fun i => x i ≠ 0)
  have ht : nonzeroValues x ⊆ S.image x := by
    intro a ha
    obtain ⟨ha,i,rfl⟩ := mem_nonzero_values.mp ha
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  have hh : m < S.card := (many_values hx hn).trans_le ((card_le_card ht).trans card_image_le)
  let T := univ.filter (fun i => x i = 0)
  have he : Disjoint T S := disjoint_left.mpr fun _ ht hs =>
    (mem_filter.mp hs).2 (mem_filter.mp ht).2
  have hc := card_le_univ (T ∪ S)
  rw [card_union_of_disjoint he,Fintype.card_fin] at hc
  exact lt_of_lt_of_le (Nat.add_lt_add_left hh T.card) hc

end Septic.CurveIndex
