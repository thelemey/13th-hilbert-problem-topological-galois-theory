import Septic.WildExtension

/-! Записка 56. §3. Верхняя граница индекса ветвления по порядкам степеней униформизатора. -/
namespace Septic.Wild
open Finset Module Frobenius
open scoped Classical WithZero
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] {v : Valuation K ℤᵐ⁰} {w : Valuation L ℤᵐ⁰}

private theorem residues_equal {e x y : ℤ} {i j : Fin e.toNat}
    (h : e*x+i.val = e*y+j.val) : i = j := by
  have hn : 0 ≤ e := by omega
  have hh {x y : ℤ} (hxy : x < y) : e*x + e ≤ e*y := by
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) hn
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have := hh hlt
    omega
  · exact Fin.ext (by omega)
  · have := hh hgt
    omega

theorem index_le [FiniteDimensional K L] (hv : CurvePlace k v) (hw : CurvePlace k w)
    (ha : AbovePlace v w) : ramIndex v w ≤ (finrank K L:ℤ) := by
  let e := ramIndex v w
  let π := localParameter w
  have hp : UniformizerAt w π := hw.parameter
  suffices hi : LinearIndependent K (fun i : Fin e.toNat => π^i.val) by
    have := hi.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    change e ≤ _
    omega
  apply Fintype.linearIndependent_iff.mpr
  intro b hb i
  by_contra hn
  let f (i : Fin e.toNat) := algebraMap K L (b i) * π^i.val
  have ho (j) (hj : f j ≠ 0) : placeOrder w (f j) = e * placeOrder v (b j) + j.val := by
    have hc : algebraMap K L (b j) ≠ 0 := left_ne_zero_of_mul hj
    unfold f
    rw [order_mul w hc (pow_ne_zero _ hp.1),ha.order hv
      ((map_ne_zero_iff _ (algebraMap K L).injective).mp hc),p_order,hp.2,mul_one]
  have hi : f i ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hn) (pow_ne_zero _ hp.1)
  obtain ⟨j,hj,hm⟩ := exists_max_image univ (fun l => w (f l)) ⟨i,mem_univ i⟩
  have hj' : w (f j) ≠ 0 := ne_of_gt ((lt_of_le_of_ne (WithZero.zero_le _)
    (val_ne_zero w hi).symm).trans_le (hm i (mem_univ i)))
  have hs : w (∑ l, f l) = w (f j) := by
    apply w.map_sum_eq_of_lt hj hj'
    intro l hl
    letI : DecidableEq (Fin e.toNat) := fun i j => Classical.propDecidable (i = j)
    obtain ⟨hl,hd⟩ := mem_sdiff.mp hl
    refine lt_of_le_of_ne (hm _ hl) fun h => hd (mem_singleton.mpr ?_)
    have hl' : f l ≠ 0 := fun hz => hj' (h.symm.trans (by rw [hz,map_zero]))
    have hj'' : f j ≠ 0 := fun hz => hj' (by rw [hz,map_zero])
    have he : placeOrder w (f l) = placeOrder w (f j) := by rw [placeOrder,h,placeOrder]
    rw [ho l hl',ho j hj''] at he
    exact residues_equal he
  simp only [Algebra.smul_def] at hb
  exact hj' (hs.symm.trans (by rw [show ∑ l, f l = 0 from hb,map_zero]))

end Septic.Wild
