import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Lattice
import Septic.PeriodRank

/-! Записка 32, §§3 и 5. Оценка по симметриям отношения форм.
Вместо делимости степени используем размер общего слоя отношения. -/
namespace Septic.PeriodOrbit
open Polynomial
variable {K ι : Type} [Field K] [Fintype ι] {p q : K[X]} {a b n : ℕ}

theorem fiber_bound (hi : ∀ c : K, p ≠ C c * q) (hp : p.natDegree < a)
    (hq : q.natDegree < a) {f : ι → K} (hf : Function.Injective f)
    {c : K} (he : ∀ i, p.eval (f i) = c * q.eval (f i)) :
    Fintype.card ι < a := by
  by_contra hn
  have hd : (p - C c * q).natDegree < Fintype.card ι :=
    ((natDegree_sub_le _ _).trans_lt
      (max_lt hp ((natDegree_C_mul_le _ _).trans_lt hq))).trans_le (le_of_not_gt hn)
  apply hi c
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hf _ hd
  intro i
  rw [eval_sub,eval_C_mul,he,sub_self]

variable [Infinite K] {N D : ι → K[X]} {e : K[X]}

theorem separate (hd : ∀ i, D i ≠ 0)
    (hdiff : ∀ i j, i ≠ j → N i * D j ≠ N j * D i)
    (he : e ≠ 0) : ∃ x : K, e.eval x ≠ 0 ∧ (∀ i, (D i).eval x ≠ 0) ∧
      Function.Injective (fun i => (N i).eval x / (D i).eval x) := by
  let T := {z : ι × ι // z.1 ≠ z.2}
  let R (t : T) := N t.val.1 * D t.val.2 - N t.val.2 * D t.val.1
  have hr (t : T) : R t ≠ 0 := sub_ne_zero.mpr (hdiff _ _ t.property)
  have h1 := Set.finite_iUnion (fun i => finite_setOf_isRoot (hd i))
  have h2 := Set.finite_iUnion (fun t => finite_setOf_isRoot (hr t))
  obtain ⟨x,hx⟩ := ((finite_setOf_isRoot he).union (h1.union h2)).exists_notMem
  have hxd (i : ι) : (D i).eval x ≠ 0 :=
    fun h => hx (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨i,h⟩)))
  refine ⟨x,fun h => hx (Or.inl h),hxd,?_⟩
  intro i j hij
  by_contra hn
  apply hx
  refine Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨(i,j),hn⟩,?_⟩))
  change (N i * D j - N j * D i).eval x = 0
  rw [eval_sub,eval_mul,eval_mul,sub_eq_zero]
  exact (div_eq_div_iff (hxd i) (hxd j)).mp hij

theorem symmetry_bound (hi : ∀ c : K, p ≠ C c * q) (hp : p.natDegree < a)
    (hq : q.natDegree < a) (hq0 : q ≠ 0)
    (hd : ∀ i, D i ≠ 0)
    (hdiff : ∀ i j, i ≠ j → N i * D j ≠ N j * D i)
    (he : e ≠ 0)
    (hinv : ∀ x, e.eval x ≠ 0 → ∀ i, (D i).eval x ≠ 0 →
      p.eval ((N i).eval x / (D i).eval x) * q.eval x =
      p.eval x * q.eval ((N i).eval x / (D i).eval x)) :
    Fintype.card ι < a := by
  obtain ⟨x,hx,hxd,hf⟩ := separate hd hdiff (mul_ne_zero he hq0)
  rw [eval_mul] at hx
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hx
  apply fiber_bound hi hp hq hf (c:=p.eval x / q.eval x)
  intro i
  rw [div_mul_eq_mul_div₀,eq_div_iff h2]
  exact hinv x h1 i (hxd i)

theorem numerical {m : ℕ} (hm : 0 < m) (ha : m < a) (hb : m < b)
    (hn : a+b+2 = n) :
    2*m+4 ≤ n ∧ (n ≤ 7 → m = 1) ∧ (n ≤ 9 → m ≤ 2) := by omega

end Septic.PeriodOrbit

/-! Записка 32, следствие 2. Случай нетривиальной симметрии. -/
namespace Septic.PeriodOrbit
open Polynomial Module
variable {K V ι : Type} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [Fintype ι] {p q : K[X]} {a b : ℕ} {N D : ι → K[X]} {e : K[X]}

open scoped Classical

theorem small (hp : p ≠ 0) (hq : q ≠ 0) (hle : q.natDegree ≤ p.natDegree)
    (ha : p.natDegree < a) (hab : a ≤ b) (hn : a+b+2 ≤ 9)
    (A : K[X] →ₗ[K] V)
    (hA : ∀ x y : degreeLT K b, A (p*x.val + q*y.val) = 0)
    (hcard : 2 ≤ Fintype.card ι)
    (hd : ∀ i, D i ≠ 0)
    (hdiff : ∀ i j, i ≠ j → N i * D j ≠ N j * D i)
    (he : e ≠ 0)
    (hi : ∀ c : K, p / GCDMonoid.gcd p q ≠ C c * (q / GCDMonoid.gcd p q))
    (hinv : ∀ x, e.eval x ≠ 0 → ∀ i, (D i).eval x ≠ 0 →
      (p / GCDMonoid.gcd p q).eval ((N i).eval x / (D i).eval x) *
        (q / GCDMonoid.gcd p q).eval x =
      (p / GCDMonoid.gcd p q).eval x *
        (q / GCDMonoid.gcd p q).eval ((N i).eval x / (D i).eval x)) :
    finrank K (LinearMap.range (A.domRestrict (degreeLT K (a-1+b)))) = 0 := by
  let d := GCDMonoid.gcd p q
  have hd0 : d ≠ 0 := gcd_ne_zero_of_right hq
  have hu : p / d ≠ 0 := left_div_gcd_ne_zero hp
  have hv : q / d ≠ 0 := right_div_gcd_ne_zero hq
  have h1 := natDegree_mul hd0 hu
  have h2 := natDegree_mul hd0 hv
  rw [EuclideanDomain.mul_div_cancel' hd0 (GCDMonoid.gcd_dvd_left p q)] at h1
  rw [EuclideanDomain.mul_div_cancel' hd0 (GCDMonoid.gcd_dvd_right p q)] at h2
  have hh : (q/d).natDegree < (p/d).natDegree+1 := by omega
  have hbound := symmetry_bound hi (Nat.lt_succ_self _) hh hv hd hdiff he hinv
  have hr := PeriodProducts.movement hp hq hle ha hab A hA
  omega

end Septic.PeriodOrbit
