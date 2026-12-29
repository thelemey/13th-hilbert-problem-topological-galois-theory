import Mathlib.FieldTheory.IsAlgClosed.Basic
import Septic.HasseResidueAvoid
import Septic.HasseGaussRestriction

/-! Записка 55. §6. Масштаб, деление на который сохраняет нулевые вычеты конечного набора констант. -/
namespace Septic.HasseWitt
open IsLocalRing Finset Polynomial
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {W : ValuationSubring K} {V : ValuationSubring Ω} {j : Resid W →+* Resid V}

theorem small_scale [IsAlgClosed K] (s : Finset K)
    (hs : ∀ a ∈ s, Reduces W a 0) (hn : ∃ a ∈ s, a ≠ 0) :
    ∃ d : K, d ≠ 0 ∧ Reduces W d 0 ∧ ∀ a ∈ s, Reduces W (a/d) 0 := by
  obtain ⟨z,hz,hz'⟩ := hn
  obtain ⟨x,hx,hm⟩ := s.exists_max_image W.valuation ⟨z,hz⟩
  have hh (a) (ha : a ∈ s) := (W.valuation_le_iff a x).mp (hm a ha)
  have he : x ≠ 0 := by
    obtain ⟨u,hu⟩ := hh z hz
    intro h
    exact hz' (hu.symm.trans (by rw [h,mul_zero]))
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  have hd' : d ≠ 0 := by intro h;exact he (by rw [← hd,h];simp)
  have h0 : Reduces W d 0 := by
    by_contra hb
    obtain ⟨y,hy⟩ := inverse_integral hb
    have hu := (hs x hx).mul hy
    rw [← hd,sq,mul_assoc,mul_inv_cancel₀ hd',mul_one,zero_mul] at hu
    exact hb hu
  refine ⟨d,hd',h0,?_⟩
  intro a ha
  obtain ⟨b,hb⟩ := hh a ha
  have hr : Reduces W b.val (residue W b) := ⟨b,rfl,rfl⟩
  have hr' := hr.mul h0
  rw [mul_zero] at hr'
  have ha' : a/d = b.val*d := by
    rw [div_eq_iff hd',mul_assoc,← sq,hd]
    exact hb.symm
  rwa [ha']

def SmallCoeffs (W : ValuationSubring K) (P : K[X]) : Prop :=
  ∀ i, Reduces W (P.coeff i) 0

def ScaledCoeffs (W : ValuationSubring K) (d : K) (P : K[X]) : Prop :=
  ∀ i, Reduces W (P.coeff i/d) 0

theorem common_scale [IsAlgClosed K] {P Q : K[X]} {z : K}
    (hz : z ≠ 0) (hz' : Reduces W z 0) (hp : SmallCoeffs W P) (hq : SmallCoeffs W Q) :
    ∃ d : K, d ≠ 0 ∧ Reduces W d 0 ∧ ScaledCoeffs W d P ∧ ScaledCoeffs W d Q := by
  classical
  let s := insert z (P.support.image P.coeff ∪ Q.support.image Q.coeff)
  have h (x) (hx : x ∈ s) : Reduces W x 0 := by
    rcases mem_insert.mp hx with rfl|h
    · exact hz'
    rcases mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hp i
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hq i
  obtain ⟨d,hd,hd',he⟩ := small_scale s h ⟨z,mem_insert_self ..,hz⟩
  have ht (T : K[X]) (hT : T.support.image T.coeff ⊆ s) : ScaledCoeffs W d T := by
    intro i
    by_cases hi : T.coeff i = 0
    · rw [hi,zero_div];exact Reduces.zero W
    exact he _ (hT (mem_image_of_mem _ (mem_support_iff.mpr hi)))
  exact ⟨d,hd,hd',ht P (fun _ hx => mem_insert_of_mem (mem_union_left _ hx)),
    ht Q (fun _ hx => mem_insert_of_mem (mem_union_right _ hx))⟩

end Septic.HasseWitt
