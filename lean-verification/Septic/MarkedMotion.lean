import Septic.MotionChart
import Septic.HamiltonMotion

/-! Записка 46. В точке с шестью равными знаками существует
дробно-линейная карта с первым движением ровно в особой метке. -/
namespace Septic
open Finset IntermediateField
open scoped WithZero
variable {k M : Type} [Field k] [Field M] [Algebra k M] {S : Finset (Valuation M ℤᵐ⁰)}
    {y t : Label → M} {p q s : M} {g : ℕ} {v : Valuation M ℤᵐ⁰}
    {d : Valuation M ℤᵐ⁰ → SignProfile}

variable {u : Label → Resid v.valuationSubring} {U r : Resid v.valuationSubring}
    {b : SignProfile} {i j : Label} {w : M} [CharZero M] [CharZero (Resid v.valuationSubring)]

omit [CharZero M] [CharZero (Resid v.valuationSubring)] in
theorem deviation_motion {A : Label → M} {f : Label → M}
    (hi : f i ≠ 0) (hs : v (f i) < 1)
    (hj : ∀ l, l ≠ i → Reduces v.valuationSubring (f l / f i) 0)
    (he : ∀ l, v (A l - t l) = v (f l)) : FirstMotion v A t i := by
  refine ⟨fun h => val_ne_zero v hi ((he i).symm.trans (by rw [h,map_zero])),
    (he i).trans_lt hs,fun l hl => ?_⟩
  have hh := (hj l hl).val_lt.mpr rfl
  rwa [he,he,← div_lt_one₀ (lt_of_le_of_ne (WithZero.zero_le _) (val_ne_zero v hi).symm),
    ← v.map_div]

theorem SignLimit.marked_motion (H : SignLimit v t (fiberVector y t q) p q s u U r b)
    (h : BranchFiber y t p q s) (ha : b.A = ∅) (hm : b.mark = some i) :
    ∃ A : Label → M, ProjectivePair y A ∧ FirstMotion v A t i := by
  obtain ⟨j,hj⟩ := exists_ne i
  have hi := (H.marked i).mp hm
  have hu (l) (hl : l ≠ i) : u l ≠ U := hi ▸ H.inj.ne hl
  have hw (l) : Reduces v.valuationSubring (fiberVector y t q l) ((-r)*(u l-U)) := by
    rw [neg_mul]
    exact H.neg (by simp [ha])
  let w := fiberVector y t q j
  have hr := neg_ne_zero.mpr H.scale
  have hw' : MarkedAt v p q s (t j) w (t i) (fiberVector y t q i) U (-r) (u j) :=
    ⟨H.ne,hr,hu j hj,H.left,H.right,by rw [neg_sq];exact H.unit,H.labels j,hw j,
      hi ▸ H.labels i,by simpa [hi] using hw i,H.sq j,H.sq i⟩
  let c := chartScale p q (t j) w
  let β := chartError p q (t j)
  let z (l : Label) := c*y l
  let C := correctedChart p q β t z
  let R (l : Label) := C l - q
  have hc : Reduces v.valuationSubring c (-r)⁻¹ :=
    reduces_scale H.left H.right (H.labels j) (hw j) (hu j hj) hr
  have hg : ProjectivePair y z :=
    ⟨c,0,0,1,by simpa using hc.ne_zero (inv_ne_zero hr),fun l => by simp [z]⟩
  have hz (l) : Reduces v.valuationSubring (z l*(t l-q)) (signedValue univ u U l) := by
    have hu := hc.mul (hw l)
    simp only [fiberVector,inv_mul_cancel_left₀ hr,← mul_assoc] at hu
    simpa only [signedValue,mem_univ,if_true] using hu
  have hb := reduces_chart_error H.left H.right (H.labels j) (hu j hj)
  have he (l) := (reduces_factor H.left H.right hb H.labels l).ne_zero one_ne_zero
  have ht (l) : z l ^ 2 * (t l-q) = (1+(p-q)^2*β)*(t l-p) := by
    apply chart_adjusted (h.seven_squares j) h.scale (h.left j) (h.right j)
    rw [h.square,moving,mul_assoc,div_mul_cancel₀ _ (h.right l)]
  have hC : ProjectivePair z C := corrected_graph (sub_ne_zero.mpr h.distinct) he ht
  have hR : ProjectivePair C R :=
    ⟨1,-q,0,1,by simp,fun l => by simp [R,sub_eq_add_neg]⟩
  have hR' (l) : v (R l) ≤ 1 :=
    ((corrected_limit univ H.left H.right hb H.labels hz l).sub H.right).val_le
  obtain ⟨hA,hv⟩ := motion_projective H.left H.right hb R hR'
  refine ⟨_,hg.trans (hC.trans (hR.trans hA)),?_⟩
  let f (l) := deviation p q (t j) w (t l) (fiberVector y t q l)
  apply deviation_motion (f := f) hw'.deviation_ne (hw'.reduces_zero.val_lt.mpr rfl)
    (fun l hl => hw'.smaller_error (H.labels l) (hu l hl) (hw l) (H.sq l))
  intro l
  have hw₁ : v w = 1 := hw'.root.val_eq (mul_ne_zero hr (sub_ne_zero.mpr (hu j hj)))
  have hn : w ≠ 0 := fun h => zero_ne_one ((map_zero v).symm.trans (h ▸ hw₁))
  have he' : R l = (t l-q + chartScale p q (t j) w*y l*(t l-q)) /
      (2*chartFactor p q β (t l)) := by simp only [R,C,correctedChart,add_sub_cancel_left];rfl
  have h₀ : (p-q)*β*R l+1 ≠ 0 := fun h =>
    zero_ne_one ((map_zero v).symm.trans (h ▸ hv l))
  have h₁ : v (4:M) = 1 :=
    (Reduces.ofNat v.valuationSubring 4).val_eq (by norm_num)
  have h₂ := congrArg v (motion_error hn (he l) he' h₀)
  rw [map_mul,map_mul,map_mul,h₁,hw₁,hv,one_mul,one_mul,mul_one] at h₂
  exact h₂

end Septic
