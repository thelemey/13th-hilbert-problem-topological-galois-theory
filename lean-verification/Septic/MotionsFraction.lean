import Septic.MotionsStable
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-! Записка 61. §§3–5. Представление элементов совместного поля с числителем и знаменателем одного веса. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {H : M[X] →+ M[X]} {s t : Set M[X]} {N : M[X]}
variable {Ω : Type} [Field Ω] [Algebra M Ω] {z x y : Ω}

def Presented (H : M[X] →+ M[X]) (R : M[X]) (z x : Ω) : Prop :=
  ∃ (L : M[X]) (s : Set M[X]), Stable H R L s ∧
    ∃ P ∈ s, ∃ Q ∈ s, aeval z Q ≠ 0 ∧ aeval z P = x * aeval z Q

def OnConstants (H : M[X] →+ M[X]) (R : M[X]) : Prop :=
  ∀ c : M, ∃ b : M, H (C c) = R * C b

theorem Presented.constant (hc : OnConstants H R) (z : Ω) (c : M) :
    Presented H R z (algebraMap M Ω c) := by
  refine ⟨0,Set.range C,?_,C c,Set.mem_range_self _,C 1,Set.mem_range_self _,
    by simp,by simp⟩
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,hb⟩ := hc a
  exact ⟨C b,Set.mem_range_self _,by rw [hb,zero_mul,zero_add]⟩

theorem Presented.invariant (R : M[X]) (hc : IsCoprime P Q) (hh : H P * Q = P * H Q)
    (hq : aeval z Q ≠ 0) : Presented H R z (aeval z P / aeval z Q) := by
  obtain ⟨L,hp,he⟩ := common_weight hc hh
  exact ⟨L,_,Stable.eigen hp he R,P,by simp,Q,by simp,hq,(div_mul_cancel₀ _ hq).symm⟩

theorem Presented.add (h : Leibniz H) (hx : Presented H R z x) (hy : Presented H R z y) :
    Presented H R z (x+y) := by
  obtain ⟨L,s,hs,P,hP,Q,hQ,hq,hp⟩ := hx
  obtain ⟨N,t,ht,A,hA,B,hB,hb,ha⟩ := hy
  refine ⟨_,_,hs.products ht h,P*B+Q*A,Products.add (.mul hP hB) (.mul hQ hA),
    Q*B,Products.mul hQ hB,by rw [map_mul];exact mul_ne_zero hq hb,?_⟩
  rw [map_add,map_mul,map_mul,map_mul,hp,ha]
  ring

theorem Presented.mul (h : Leibniz H) (hx : Presented H R z x) (hy : Presented H R z y) :
    Presented H R z (x*y) := by
  obtain ⟨L,s,hs,P,hP,Q,hQ,hq,hp⟩ := hx
  obtain ⟨N,t,ht,A,hA,B,hB,hb,ha⟩ := hy
  refine ⟨_,_,hs.products ht h,P*A,Products.mul hP hA,
    Q*B,Products.mul hQ hB,by rw [map_mul];exact mul_ne_zero hq hb,?_⟩
  rw [map_mul,map_mul,hp,ha]
  ring

theorem Presented.inv (hx : Presented H R z x) : Presented H R z x⁻¹ := by
  by_cases hn : x = 0
  · rw [hn,inv_zero]; exact hn ▸ hx
  obtain ⟨L,s,hs,P,hP,Q,hQ,hq,hp⟩ := hx
  exact ⟨L,s,hs,Q,hQ,P,hP,by rw [hp];exact mul_ne_zero hn hq,
    by rw [hp,inv_mul_cancel_left₀ hn]⟩

theorem presented_adjoin (h : Leibniz H) (hc : OnConstants H R) {S : Set Ω}
    (hs : ∀ a ∈ S, Presented H R z a) (hx : x ∈ IntermediateField.adjoin M S) :
    Presented H R z x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha => exact hs a ha
  | algebraMap c => exact Presented.constant hc z c
  | add _ _ _ _ ha hb => exact ha.add h hb
  | inv _ _ ha => exact ha.inv
  | mul _ _ _ _ ha hb => exact ha.mul h hb

end Septic.Motions
