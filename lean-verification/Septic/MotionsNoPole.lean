import Septic.MotionsFraction
import Septic.MotionsOrder
import Mathlib.RingTheory.Algebraic.Basic

/-! Записка 61. §§3–5. Если два инварианта порождают поле, то у продолженного дифференцирования нет полюса в простой критической точке. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {H : M[X] →+ M[X]} {s t : Set M[X]} {N : M[X]}
variable {Ω : Type} [Field Ω] [Algebra M Ω] {z x y : Ω}

theorem no_pole [CharZero M] (h : Leibniz H) (hc : OnConstants H R)
    (ht : Transcendental M z) (hz : Presented H R z z) {w : M}
    (hr : R.rootMultiplicity w = 1) : eval w (H (X-C w)) = 0 := by
  by_contra hp
  have hh := hz.add h (Presented.constant hc z (-w))
  obtain ⟨L,s,hs,P,hP,Q,hQ,hq,he⟩ := hh
  have hd : P = (X-C w)*Q := by
    apply transcendental_iff_injective.mp ht
    rw [map_mul,map_sub,aeval_X,aeval_C,he,map_neg,sub_eq_add_neg]
  have hQ' : Q ≠ 0 := fun h0 => hq (by rw [h0,map_zero])
  have hP' : P ≠ 0 := hd.symm ▸ mul_ne_zero (X_sub_C_ne_zero _) hQ'
  obtain ⟨m,hm⟩ := hs.even h hr hp hP hP'
  obtain ⟨n,hn⟩ := hs.even h hr hp hQ hQ'
  rw [hd,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hQ'),
    rootMultiplicity_X_sub_C_self] at hm
  omega

theorem critical_fixed [CharZero M] (h : Leibniz H) (hc : OnConstants H R)
    (ht : Transcendental M z) {S : Set Ω} (hs : ∀ a ∈ S, Presented H R z a)
    (hg : z ∈ IntermediateField.adjoin M S) {w : M}
    (hr : R.rootMultiplicity w = 1) : eval w (H X) = 0 := by
  have hz : R ≠ 0 := by intro he;rw [he,rootMultiplicity_zero] at hr;contradiction
  have hw : R.IsRoot w := (rootMultiplicity_pos hz).mp (by rw [hr];decide)
  obtain ⟨b,hb⟩ := hc w
  have he := no_pole h hc ht (presented_adjoin h hc hs hg) hr
  rwa [map_sub,hb,eval_sub,eval_mul,show eval w R = 0 from hw,zero_mul,sub_zero] at he

end Septic.Motions
