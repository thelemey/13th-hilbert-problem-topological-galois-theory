import Septic.QuadraticFraction
import Septic.PlaceInverse
import Septic.Recenter

/-! Записка 51. Равенство норм в однородных координатах для квадратичной дроби. -/
namespace Septic.Parameters
open Finset
open scoped Classical WithZero
variable {M : Type} [Field M] {v : Valuation M ℤᵐ⁰}
    {x y t : Label → M} {a b c d p q r : M} {i j l : Label} {m n : ℤ}
variable {k : Type} [Field k] [Algebra k M]
namespace DegreeTwo
variable {R : DegreeTwo M}

structure Good (v : Valuation M ℤᵐ⁰) (R : DegreeTwo M) : Prop where
  ha : v R.a ≤ 1
  hb : v R.b ≤ 1
  hc : v R.c ≤ 1
  hd : v R.d ≤ 1
  he : v R.e ≤ 1
  hf : v R.f ≤ 1
  hA : R.A ≠ 0 → v R.A = 1
  hB : R.B ≠ 0 → v R.B = 1
  hC : v R.C ≤ 1
  det : v R.det = 1

theorem good_map (Q : DegreeTwo k) (hv : CurvePlace k v) :
    Good v (Q.map (algebraMap k M)) := by
  let j := algebraMap k M
  have hh (z : k) (hz : j z ≠ 0) : v (j z) = 1 := unit_of_order hz (hv.constant_order z)
  have he : v (j Q.det) = 1 := hh _ ((map_ne_zero_iff j j.injective).mpr Q.res)
  refine ⟨hv.2 _,hv.2 _,hv.2 _,hv.2 _,hv.2 _,hv.2 _,?_,?_,?_,?_⟩
  · simpa only [A,map,map_mul,map_sub] using hh Q.A
  · simpa only [B,map,map_mul,map_sub] using hh Q.B
  · simpa only [C,map,map_mul,map_sub] using hv.2 Q.C
  simpa only [det,A,B,C,map,map_mul,map_sub,map_pow] using he

theorem bound_scalar {s : ℤᵐ⁰} (ha : v a ≤ 1) (hb : v b ≤ s) : v (a*b) ≤ s := by
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_right ha (WithZero.zero_le _)).trans (by rwa [one_mul])

theorem bound_unit (h : a ≠ 0 → v a = 1) : v a ≤ 1 := by
  by_cases hn : a = 0
  · simp [hn]
  exact (h hn).le

theorem bound_quadratic (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1) (p : M) :
    v (a*p^2+b*p+c) ≤ max (v p) 1 ^ 2 := by
  have hu : (1:ℤᵐ⁰) ≤ max (v p) 1 := le_max_right _ _
  have hh := le_self_pow₀ hu (by decide : (2:ℕ) ≠ 0)
  have hs : v (p^2) ≤ max (v p) 1 ^ 2 := by
    rw [map_pow]
    exact pow_le_pow_left₀ (WithZero.zero_le _) (le_max_left _ _) _
  exact v.map_add_le (v.map_add_le (bound_scalar ha hs)
    (bound_scalar hb ((le_max_left _ _).trans hh))) (hc.trans (hu.trans hh))

theorem Good.norm (h : Good v R) (p : M) :
    max (v (R.num p)) (v (R.den p)) = max (v p) 1 ^ 2 := by
  let w := max (v p) 1
  let s := max (v (R.num p)) (v (R.den p))
  have h₁ : 1 ≤ w := le_max_right _ _
  have hp : v p ≤ w := le_max_left _ _
  have ha := bound_unit h.hA
  have hb := bound_unit h.hB
  have ht (a b) (hu : v a ≤ 1) (hv : v b ≤ 1) : v (a*R.den p-b*R.num p) ≤ s :=
    v.map_sub_le (bound_scalar hu (le_max_right _ _)) (bound_scalar hv (le_max_left _ _))
  have hx : v (R.X p) ≤ s := ht _ _ h.ha h.hd
  have hu : v (R.U p) ≤ s := ht _ _ h.hb h.he
  have hv : v (R.V p) ≤ s := ht _ _ h.hc h.hf
  have hs : s ≤ w*s := by simpa using mul_le_mul_of_nonneg_right h₁ (WithZero.zero_le s)
  have mul {x y : M} (h : v x ≤ w) (g : v y ≤ s) : v (x*y) ≤ w*s := by
    rw [map_mul]
    exact mul_le_mul h g (WithZero.zero_le _) (WithZero.zero_le _)
  have hlow : 1 ≤ w*s := by
    rw [← h.det,R.bezout p]
    exact v.map_add_le (bound_scalar ha (hu.trans hs))
      (mul (v.map_sub_le (bound_scalar ha hp) (hb.trans h₁)) hx)
  have hhigh : v p ^ 3 ≤ w*s := by
    rw [← map_pow,← one_mul (v _),← h.det,← map_mul,R.bezout_rev]
    have hn : v (-R.C) ≤ 1 := by rw [v.map_neg];exact h.hC
    exact v.map_add_le (bound_scalar hn (v.map_add_le (by rw [mul_comm];exact mul hp hu)
      (hv.trans hs))) (bound_scalar hb (mul hp hv))
  apply le_antisymm (max_le (bound_quadratic h.ha h.hb h.hc p) (bound_quadratic h.hd h.he h.hf p))
  change w^2 ≤ s
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h₁)
  rw [← pow_succ']
  rcases le_total (v p) 1 with he|he
  · have hw : w = 1 := max_eq_right he
    simpa only [hw,one_pow] using hlow
  have hw : w = v p := max_eq_left he
  simpa only [hw] using hhigh


end DegreeTwo

end Septic.Parameters
