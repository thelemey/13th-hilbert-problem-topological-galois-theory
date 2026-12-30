import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Content

/-! Записка 32, §5. Снимаем общий множитель двух бинарных форм.
После дегомогенизации оставляем ограничение на степень,
чтобы учитывать также нуль на бесконечности. -/
namespace Septic.PeriodProducts
open Polynomial Module
variable {K : Type} [Field K] {p q d : K[X]} {b l : ℕ}

noncomputable def products (p q : K[X]) (b l : ℕ) :
    degreeLT K b × degreeLT K l →ₗ[K] K[X] where
  toFun z := p * z.1.val + q * z.2.val
  map_add' x y := by
    change p * (x.1.val + y.1.val) + q * (x.2.val + y.2.val) = _
    rw [mul_add,mul_add,add_add_add_comm]
  map_smul' c z := by
    change p * (c • z.1.val) + q * (c • z.2.val) = c • (p*z.1.val + q*z.2.val)
    rw [mul_smul_comm,mul_smul_comm,smul_add]

theorem rank_lt (K : Type) [Field K] (b : ℕ) :
    finrank K (degreeLT K b) = b := by
  rw [(degreeLTEquiv K b).finrank_eq,finrank_fin_fun]

theorem bounded_mul (hp : p.natDegree ≤ l) (x : degreeLT K b) :
    p * x.val ∈ degreeLT K (b+l) := by
  by_cases hz : x.val = 0
  · rw [hz,mul_zero]
    exact Submodule.zero_mem _
  by_cases h : p = 0
  · rw [h,zero_mul]
    exact Submodule.zero_mem _
  have hx := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp x.property)
  apply mem_degreeLT.mpr
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero h hz),natDegree_mul h hz]
  omega

theorem independent (hp : p ≠ 0) (hc : IsCoprime p q) :
    Function.Injective (products p q b p.natDegree) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ h
  change p * x.val + q * y.val = 0 at h
  have hd : p ∣ q * y.val := by
    rw [eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have hy : y.val = 0 := by
    by_contra hn
    exact ((natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp y.property)).not_ge
      (natDegree_le_of_dvd (hc.dvd_of_dvd_mul_left hd) hn)
  rw [hy,mul_zero,add_zero] at h
  exact Prod.ext (Subtype.ext ((mul_eq_zero.mp h).resolve_left hp)) (Subtype.ext hy)

theorem image_eq_degreeLT {V : Type} [AddCommGroup V] [Module K V]
    {f : V →ₗ[K] K[X]} {n : ℕ} (hi : Function.Injective f)
    (hl : LinearMap.range f ≤ degreeLT K n) (hr : finrank K V = n) :
    LinearMap.range f = degreeLT K n := by
  letI : FiniteDimensional K (degreeLT K n) :=
    FiniteDimensional.of_injective _ (degreeLTEquiv K n).injective
  apply Submodule.eq_of_le_of_finrank_eq hl
  exact (LinearMap.finrank_range_of_inj hi).trans (hr.trans (rank_lt K n).symm)

theorem rank_pair (K : Type) [Field K] (b l : ℕ) :
    finrank K (degreeLT K b × degreeLT K l) = b+l := by
  letI : FiniteDimensional K (degreeLT K b) :=
    FiniteDimensional.of_injective _ (degreeLTEquiv K b).injective
  letI : FiniteDimensional K (degreeLT K l) :=
    FiniteDimensional.of_injective _ (degreeLTEquiv K l).injective
  rw [finrank_prod,rank_lt,rank_lt]

theorem products_le (hp : p.natDegree ≤ l) (hq : q.natDegree ≤ l) :
    LinearMap.range (products p q b b) ≤ degreeLT K (b+l) := by
  rintro _ ⟨z,rfl⟩
  change p * z.1.val + q * z.2.val ∈ degreeLT K (b+l)
  exact Submodule.add_mem _ (bounded_mul hp z.1) (bounded_mul hq z.2)

theorem mem_products {w : K[X]} :
    w ∈ LinearMap.range (products p q b l) ↔
      ∃ x y : K[X], x ∈ degreeLT K b ∧ y ∈ degreeLT K l ∧ p*x+q*y=w := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.1.val,z.2.val,z.1.property,z.2.property,rfl⟩
  rintro ⟨x,y,hx,hy,rfl⟩
  exact ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩

theorem enlarge (p q : K[X]) (h : l ≤ b) :
    LinearMap.range (products p q b l) ≤ LinearMap.range (products p q b b) := by
  intro w hw
  obtain ⟨x,y,hx,hy,he⟩ := mem_products.mp hw
  exact mem_products.mpr ⟨x,y,hx,degreeLT_mono h hy,he⟩

theorem reduced (hp : p ≠ 0) (hc : IsCoprime p q)
    (hq : q.natDegree ≤ p.natDegree) (hb : p.natDegree ≤ b) :
    LinearMap.range (products p q b b) = degreeLT K (b+p.natDegree) := by
  have hle := products_le (b:=b) (p:=p) le_rfl hq
  have hi := enlarge p q hb
  have he := image_eq_degreeLT (independent hp hc) (hi.trans hle)
    (rank_pair K b p.natDegree)
  exact le_antisymm hle (he.ge.trans hi)

noncomputable def factor (d : K[X]) (n : ℕ) : degreeLT K n →ₗ[K] K[X] where
  toFun x := d * x.val
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

theorem common (hd : d ≠ 0) (hp : p ≠ 0) (hc : IsCoprime p q)
    (hq : q.natDegree ≤ p.natDegree) (hb : p.natDegree ≤ b) :
    finrank K (LinearMap.range (products (d*p) (d*q) b b)) = b+p.natDegree := by
  have he := reduced hp hc hq hb
  have hr : LinearMap.range (products (d*p) (d*q) b b) =
      LinearMap.range (factor d (b+p.natDegree)) := by
    ext z
    constructor
    · rintro ⟨⟨x,y⟩,rfl⟩
      have hxy : p*x.val + q*y.val ∈ degreeLT K (b+p.natDegree) := by
        rw [← he]
        exact ⟨(x,y),rfl⟩
      refine ⟨⟨_,hxy⟩,?_⟩
      change d * (p*x.val + q*y.val) = d*p*x.val + d*q*y.val
      rw [mul_add,mul_assoc,mul_assoc d q]
    rintro ⟨⟨z,hz⟩,rfl⟩
    rw [← he] at hz
    obtain ⟨⟨x,y⟩,rfl⟩ := hz
    refine ⟨(x,y),?_⟩
    change d*p*x.val + d*q*y.val = d * (p*x.val + q*y.val)
    rw [mul_add,mul_assoc,mul_assoc d q]
  have hi : Function.Injective (factor d (b+p.natDegree)) :=
    fun _ _ h => Subtype.ext (mul_left_cancel₀ hd h)
  rw [hr,LinearMap.finrank_range_of_inj hi,rank_lt]

end Septic.PeriodProducts

/-! Записка 32. Ранг ограничений на движение существенных точек. -/
namespace Septic.PeriodProducts
open Polynomial Module
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {p q : K[X]} {a b : ℕ}

open scoped Classical

theorem product_rank (hp : p ≠ 0) (hq : q ≠ 0) (hle : q.natDegree ≤ p.natDegree)
    (hb : p.natDegree ≤ b) :
    finrank K (LinearMap.range (products p q b b)) =
      b + (p / GCDMonoid.gcd p q).natDegree := by
  let d := GCDMonoid.gcd p q
  have hd : d ≠ 0 := gcd_ne_zero_of_right hq
  have hu : p / d ≠ 0 := left_div_gcd_ne_zero hp
  have hv : q / d ≠ 0 := right_div_gcd_ne_zero hq
  have h1 : d * (p / d) = p :=
    EuclideanDomain.mul_div_cancel' hd (GCDMonoid.gcd_dvd_left p q)
  have h2 : d * (q / d) = q :=
    EuclideanDomain.mul_div_cancel' hd (GCDMonoid.gcd_dvd_right p q)
  have h3 := natDegree_mul hd hu
  have h4 := natDegree_mul hd hv
  rw [h1] at h3
  rw [h2] at h4
  have hc : IsCoprime (p/d) (q/d) := isCoprime_div_gcd_div_gcd hq
  have hh := common (b:=b) hd hu hc (by omega) (by omega)
  rw [h1,h2] at hh
  exact hh

theorem movement (hp : p ≠ 0) (hq : q ≠ 0) (hle : q.natDegree ≤ p.natDegree)
    (ha : p.natDegree < a) (hab : a ≤ b)
    (D : K[X] →ₗ[K] V)
    (hD : ∀ x y : degreeLT K b, D (p*x.val + q*y.val) = 0) :
    finrank K (LinearMap.range (D.domRestrict (degreeLT K (a-1+b)))) +
      (p / GCDMonoid.gcd p q).natDegree ≤ a-1 := by
  let S := degreeLT K (a-1+b)
  letI : FiniteDimensional K S := FiniteDimensional.of_injective _
    (degreeLTEquiv K (a-1+b)).injective
  let F := D.domRestrict S
  have hl : LinearMap.range (products p q b b) ≤ (LinearMap.ker F).map S.subtype := by
    rintro z ⟨⟨x,y⟩,rfl⟩
    have hz : p*x.val + q*y.val ∈ S := by
      unfold S
      rw [Nat.add_comm]
      exact Submodule.add_mem _ (bounded_mul (by omega) x) (bounded_mul (by omega) y)
    exact ⟨⟨_,hz⟩,LinearMap.mem_ker.mpr (hD x y),rfl⟩
  have h := Submodule.finrank_mono hl
  rw [product_rank hp hq hle (by omega),Submodule.finrank_map_subtype_eq] at h
  have hr := F.finrank_range_add_finrank_ker
  have hs : finrank K S = a-1+b := rank_lt _ _
  rw [hs] at hr
  change finrank K (LinearMap.range F) + _ ≤ a-1
  omega

theorem positive_degree (hp : p ≠ 0) (hq : q ≠ 0) (hle : q.natDegree ≤ p.natDegree)
    (hi : ∀ c : K, q ≠ C c * p) :
    0 < (p / GCDMonoid.gcd p q).natDegree := by
  let d := GCDMonoid.gcd p q
  have hd : d ≠ 0 := gcd_ne_zero_of_right hq
  have hu : p / d ≠ 0 := left_div_gcd_ne_zero hp
  have hv : q / d ≠ 0 := right_div_gcd_ne_zero hq
  have h1 : d * (p / d) = p :=
    EuclideanDomain.mul_div_cancel' hd (GCDMonoid.gcd_dvd_left p q)
  have h2 : d * (q / d) = q :=
    EuclideanDomain.mul_div_cancel' hd (GCDMonoid.gcd_dvd_right p q)
  have h3 := natDegree_mul hd hu
  have h4 := natDegree_mul hd hv
  rw [h1] at h3
  rw [h2] at h4
  change 0 < (p/d).natDegree
  by_contra hn
  have he := eq_C_of_natDegree_eq_zero (p:=p/d) (by omega)
  have hf := eq_C_of_natDegree_eq_zero (p:=q/d) (by omega)
  let r := (p/d).coeff 0
  let t := (q/d).coeff 0
  have hr : r ≠ 0 := by
    intro hz
    exact hu (he.trans ((congrArg C hz).trans (map_zero C)))
  apply hi (t/r)
  calc
    q = d * C t := h2.symm.trans (congrArg (d * ·) hf)
    _ = C (t/r) * (d * C r) := by
      rw [mul_left_comm,← map_mul,div_mul_cancel₀ _ hr]
    _ = _ := congrArg (C (t/r) * ·) ((congrArg (d * ·) he.symm).trans h1)

theorem movement_bound (hp : p ≠ 0) (hq : q ≠ 0) (hle : q.natDegree ≤ p.natDegree)
    (ha : p.natDegree < a) (hab : a ≤ b) (hi : ∀ c : K, q ≠ C c * p)
    (D : K[X] →ₗ[K] V)
    (hD : ∀ x y : degreeLT K b, D (p*x.val + q*y.val) = 0) :
    finrank K (LinearMap.range (D.domRestrict (degreeLT K (a-1+b)))) ≤ a-2 := by
  have hr := movement hp hq hle ha hab D hD
  have := positive_degree hp hq hle hi
  omega

end Septic.PeriodProducts
