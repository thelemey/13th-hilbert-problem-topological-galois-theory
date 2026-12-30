import Septic.PriceGauss

/-! Записка 58. §2. Пространства функций с ограниченными полюсами и деление на уравнение. -/
namespace Septic.Price
open MvPolynomial Finset Module
open scoped Classical
variable {k D ι Γ B : Type} [Field k] [Field D] [Algebra k D]
    [LinearOrderedCommGroupWithZero Γ] {p : MvPolynomial ι D}

def Size (p : MvPolynomial ι D) (v : Valuation D Γ) (c : Γ) : Prop :=
  (∀ t, v (coeff t p) ≤ c) ∧ ∃ t, v (coeff t p) = c

variable (k) (v : B → Valuation D Γ)

noncomputable def sections (hv : ∀ i a, v i (algebraMap k D a) ≤ 1) (A : B → Γ) : Submodule k D where
  carrier := {z | ∀ i, v i z ≤ A i}
  zero_mem' := fun i => by rw [map_zero];exact zero_le'
  add_mem' := fun hx hy i => (v i).map_add_le (hx i) (hy i)
  smul_mem' a _ hx i := by
    rw [Algebra.smul_def,map_mul]
    exact (mul_le_of_le_one_left zero_le' (hv i a)).trans (hx i)

variable {k v} (hv : ∀ i a, v i (algebraMap k D a) ≤ 1) {d : B → Γ} (hs : ∀ i, Size p (v i) (d i)) (A : B → Γ)

include hs in
theorem section_mul {a : D} (ha : a ∈ sections k v hv A) (t : ι →₀ ℕ) :
    a * coeff t p ∈ sections k v hv (fun i => A i * d i) := by
  intro i
  rw [map_mul]
  exact mul_le_mul (ha i) ((hs i).1 t) zero_le' zero_le'

include hs in
theorem section_div (m : MonomialOrder ι) (hp : p ≠ 0) (q : MvPolynomial ι D)
    (hq : ∀ t, coeff t (p*q) ∈ sections k v hv (fun i => A i * d i)) (t : ι →₀ ℕ) :
    coeff t q ∈ sections k v hv A := by
  intro i
  obtain ⟨r,hr⟩ := (hs i).2
  obtain ⟨s,hz⟩ := peak_exists (v i) m hp
  have hn := lt_of_lt_of_le (zero_lt_iff.mpr hz.nz) ((hs i).1 s)
  have he := gauss_bound (v:=v i) (p:=p) (q:=q) (c:=A i * d i) m r t (fun j => hq j i)
  rw [hr,mul_comm (d i)] at he
  exact le_of_mul_le_mul_right he hn

end Septic.Price
