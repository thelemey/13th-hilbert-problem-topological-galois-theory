import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Find

/-! Записка 20, §2. Матрица пучка в произвольных базисах.
Степени 0,...,h соответствуют весам a,...,a+h. -/
namespace Septic.CharacterInterval
open Polynomial Finset
variable {K I J : Type} [Field K]

theorem initial_product (f g : K[X]) (j : ℕ)
    (hf : ∀ i < j, f.coeff i = 0) (hg : ∀ i < j, g.coeff i = 0) :
    (f*g).coeff (j+j) = f.coeff j * g.coeff j := by
  rw [coeff_mul]
  apply Finset.sum_eq_single_of_mem (j,j) (Finset.mem_antidiagonal.mpr rfl)
  rintro ⟨a,b⟩ hab hn
  have he : a+b = j+j := Finset.mem_antidiagonal.mp hab
  change f.coeff a * g.coeff b = 0
  by_cases h : a < j
  · rw [hf a h,zero_mul]
  have hb : b < j := by
    by_contra h'
    exact hn (Prod.ext (by change a = j; omega) (by change b = j; omega))
  rw [hg b hb,mul_zero]

theorem minors {n h : ℕ} (T : I → J → K[X]) (ht : ∀ i r, (T i r).natDegree ≤ h)
    (x : Fin n → K) (hi : Function.Injective x) (hn : 2*h < n)
    (hr : ∀ t i j r s, (T i r).eval (x t)*(T j s).eval (x t) =
                       (T i s).eval (x t)*(T j r).eval (x t)) (i j : I) (r s : J) :
    T i r * T j s = T i s * T j r := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
  · intro t
    rw [eval_sub,eval_mul,eval_mul,hr t,sub_self]
  rw [Fintype.card_fin]
  have bound (a b : I) (u v : J) : (T a u*T b v).natDegree ≤ h+h :=
    (natDegree_mul_le).trans (Nat.add_le_add (ht _ _) (ht _ _))
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  exact lt_of_le_of_lt (max_le (bound i j r s) (bound i j s r)) (by omega)

/-- Первая ненулевая весовая матрица имеет ранг ровно один.
Выбирается её ненулевая строка и явно находятся множители всех строк. -/
theorem first_weight {n h : ℕ} (T : I → J → K[X]) (ht : ∀ i r, (T i r).natDegree ≤ h)
    (x : Fin n → K) (hi : Function.Injective x) (hn : 2*h < n)
    (hr : ∀ t i j r s, (T i r).eval (x t)*(T j s).eval (x t) =
                       (T i s).eval (x t)*(T j r).eval (x t))
    (hne : ∃ i r, T i r ≠ 0) :
    ∃ k ≤ h, (∀ a < k, ∀ i r, (T i r).coeff a = 0) ∧
      ∃ i r, (T i r).coeff k ≠ 0 ∧
      ∀ j, ∃ c : K, ∀ s, (T j s).coeff k = c * (T i s).coeff k := by
  classical
  have hx : ∃ k, ∃ i r, (T i r).coeff k ≠ 0 := by
    obtain ⟨i,r,he⟩ := hne
    exact ⟨(T i r).natDegree,i,r,by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr he⟩
  let k := Nat.find hx
  obtain ⟨i,r,he⟩ := Nat.find_spec hx
  have ht' : k ≤ h := by
    by_contra h'
    exact he (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (ht i r) (lt_of_not_ge h')))
  have hz (a : ℕ) (ha : a < k) (j : I) (s : J) : (T j s).coeff a = 0 :=
    Classical.byContradiction fun h => Nat.find_min hx ha ⟨j,s,h⟩
  refine ⟨k,ht',hz,i,r,he,?_⟩
  intro j
  refine ⟨(T j r).coeff k / (T i r).coeff k,?_⟩
  intro s
  have eq := congrArg (fun p : K[X] => p.coeff (k+k)) (minors T ht x hi hn hr i j r s)
  dsimp only at eq
  have hp (a b : I) (u v : J) := initial_product (T a u) (T b v) k
    (fun m h => hz m h _ _) (fun m h => hz m h _ _)
  rw [hp,hp] at eq
  rw [div_mul_eq_mul_div, eq_div_iff he,mul_comm,eq,mul_comm]

end Septic.CharacterInterval
