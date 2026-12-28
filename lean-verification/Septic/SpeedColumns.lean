import Septic.SpeedBlock
import Septic.TimesSpan

/-! Записка 48. Переход от определителя к полноте суммы двух
подпространств. Первые три столбца получаются из T⁻¹, 1, T. -/
namespace Septic
variable {R S : Type} [CommRing R] [CommRing S] {M : Type} [Field M]
    {t b : Label → M} {p q : M}

theorem matrix_columns_span {A : Matrix Label Label M} (h : A.det ≠ 0)
    {V : Submodule M (Label → M)} (hv : ∀ j, (fun i => A i j) ∈ V) : V = ⊤ := by
  apply top_unique
  intro u _
  obtain ⟨w,rfl⟩ := (Matrix.mulVec_surjective_iff_isUnit (A := A)).mpr
    (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)) u
  have he : A.mulVec w = ∑ j, w j • fun i => A i j := by
    funext i
    simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ (fun j _ => V.smul_mem _ (hv j))

def timeColumn (t b : Label → M) (p q : M) (i : Label) :=
  b i/((t i-p)*(t i-q))

def rowScale (t : Label → M) (p q : M) (i : Label) :=
  (t i-p)*(t i-q)^3

theorem speed_columns (hp : ∀ i, t i-p ≠ 0) (hq : ∀ i, t i-q ≠ 0)
    {W : Submodule M (Label → M)} (ho : 1 ∈ W) (hv : moving p q ∘ t ∈ W)
    (hi : (fun i => (moving p q (t i))⁻¹) ∈ W) (hb : timeColumn t b p q ∈ W)
    (hd : (speedBlock t b p q).det ≠ 0) :
    W ⊔ timesSpan (fun i => moving p q (t i)^2) W = ⊤ := by
  let z := fun i => moving p q (t i)^2
  let V := W ⊔ timesSpan z W
  let r := rowScale t p q
  have hL (u) (hu : u ∈ W) : r*u ∈ timesSpan r V :=
    mem_timesSpan.mpr ⟨_,Submodule.mem_sup_left hu,rfl⟩
  have hR (u) (hu : u ∈ W) : r*(z*u) ∈ timesSpan r V :=
    mem_timesSpan.mpr ⟨_,Submodule.mem_sup_right (mem_timesSpan.mpr ⟨u,hu,rfl⟩),rfl⟩
  have he : timesSpan r V = ⊤ := by
    apply matrix_columns_span hd
    intro j
    fin_cases j
    · convert hL _ hi using 1
      funext i; simp [speedBlock,r,rowScale,moving]; field_simp [hp i,hq i]
    · convert hL _ ho using 1
      funext i; simp [speedBlock,r,rowScale]
    · convert hL _ hv using 1
      funext i; simp [speedBlock,r,rowScale,moving]; field_simp [hp i,hq i]
    · convert hR _ ho using 1
      funext i; simp [speedBlock,r,rowScale,z,moving]; field_simp [hp i,hq i]
    · convert hR _ hv using 1
      funext i; simp [speedBlock,r,rowScale,z,moving]; field_simp [hp i,hq i]
    · convert hR _ hb using 1
      funext i; simp [speedBlock,r,rowScale,z,moving,timeColumn]; field_simp [hp i,hq i]
    · convert hL _ hb using 1
      funext i; simp [speedBlock,r,rowScale,timeColumn]; field_simp [hp i,hq i]
  have hinj : Function.Injective (fun w => r*w) := by
    intro f g h
    funext i
    exact mul_left_cancel₀ (mul_ne_zero (hp i) (pow_ne_zero 3 (hq i))) (congrFun h i)
  apply Submodule.eq_top_of_finrank_eq
  exact (timesSpan_rank hinj V).symm.trans (by rw [he,finrank_top])

end Septic
