import Septic.MotionsStable

/-! Записка 61. §5. В простой критической точке с движущимся значением операция понижает положительный порядок ровно на два. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {H : M[X] →+ M[X]} {s t : Set M[X]} {N : M[X]}
variable {w : M}

theorem Leibniz.power (h : Leibniz H) (p : M[X]) (n : ℕ) :
    H (p^(n+1)) = p^n * (C ((n : M)+1) * H p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p (n+1),h _ _,ih,pow_succ,Nat.cast_succ]
    simp only [map_add,map_one]
    ring

theorem leading [CharZero M] (h : Leibniz H) (hp : eval w (H (X-C w)) ≠ 0)
    (L : M[X]) (hn : P ≠ 0) {n : ℕ} (hm : P.rootMultiplicity w = n+1) :
    H P - L*P ≠ 0 ∧ (H P - L*P).rootMultiplicity w = n := by
  obtain ⟨q,he,hq⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn w
  rw [hm] at he
  rw [dvd_iff_isRoot,IsRoot] at hq
  let p := X-C w
  let U := C ((n : M)+1)*H p*q + p*(H q-L*q)
  have hc : (n : M)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have he' : eval w U ≠ 0 := by
    have hz : eval w p = 0 := by simp [p]
    simp only [U,eval_add,eval_mul,eval_C,hz,zero_mul,add_zero]
    exact mul_ne_zero (mul_ne_zero hc hp) hq
  have hu : U ≠ 0 := by intro hf;rw [hf,eval_zero] at he';exact he' rfl
  have hd : H P - L*P = U * (X-C w)^n := by
    rw [he,h _ _,h.power,pow_succ]
    unfold U p
    ring
  rw [hd,rootMultiplicity_mul_X_sub_C_pow hu,rootMultiplicity_eq_zero
    (show ¬ IsRoot U w from he'),zero_add]
  exact ⟨mul_ne_zero hu (pow_ne_zero _ (X_sub_C_ne_zero _)),rfl⟩

theorem Stable.drop [CharZero M] (hs : Stable H R L s) (h : Leibniz H)
    (hr : R.rootMultiplicity w = 1) (hp : eval w (H (X-C w)) ≠ 0)
    (ha : P ∈ s) (hn : P ≠ 0) {n : ℕ} (hm : P.rootMultiplicity w = n+1) :
    ∃ Q ∈ s, Q ≠ 0 ∧ Q.rootMultiplicity w + 2 = P.rootMultiplicity w := by
  obtain ⟨Q,hq,he⟩ := hs _ ha
  obtain ⟨h0,h1⟩ := leading h hp L hn hm
  rw [he,add_sub_cancel_left] at h0 h1
  rw [rootMultiplicity_mul h0,hr] at h1
  exact ⟨Q,hq,right_ne_zero_of_mul h0,by omega⟩

theorem Stable.even [CharZero M] (hs : Stable H R L s) (h : Leibniz H)
    (hr : R.rootMultiplicity w = 1) (hp : eval w (H (X-C w)) ≠ 0)
    (ha : P ∈ s) (hn : P ≠ 0) : ∃ n : ℕ, P.rootMultiplicity w = 2*n := by
  suffices ∀ m : ℕ, ∀ A ∈ s, A ≠ 0 → A.rootMultiplicity w = m → ∃ n : ℕ, m = 2*n from
    this _ P ha hn rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A hA h0 hm
    cases m with
    | zero => exact ⟨0,rfl⟩
    | succ m =>
      obtain ⟨B,hB,hb,he⟩ := hs.drop h hr hp hA h0 hm
      obtain ⟨n,he'⟩ := ih (B.rootMultiplicity w) (by omega) B hB hb rfl
      exact ⟨n+1,by omega⟩

end Septic.Motions
