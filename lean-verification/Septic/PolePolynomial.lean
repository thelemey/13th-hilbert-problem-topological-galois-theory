import Septic.RepeatedPoint

/-! Записка 44, §3. Умножаем все обратные разности на одно произведение Q.
Полученный многочлен от полюса не равен нулю уже в любой простой точке. -/
namespace Septic
open Polynomial Finset
variable {M : Type} [Field M] {s : Finset Label} {x : Label → M}

noncomputable def deleted (s : Finset Label) (x : Label → M) (i : Label) :=
  pointsPolynomial (s.erase i) x

noncomputable def polePolynomial (s : Finset Label) (x : Label → M) : M[X] :=
  obstruction (s.card : M[X]) sᶜ.card (∑ i ∈ s, deleted s x i)
    (∑ i ∈ s, deleted s x i^2) (∑ i ∈ s, deleted s x i^3)

theorem pole_evaluation (s : Finset Label) (x : Label → M) (z : M) :
    eval z (polePolynomial s x) =
    obstruction (s.card : M) sᶜ.card (∑ i ∈ s, eval z (deleted s x i))
      (∑ i ∈ s, eval z (deleted s x i)^2) (∑ i ∈ s, eval z (deleted s x i)^3) := by
  change evalRingHom z _ = _
  simp only [polePolynomial,obstruction,map_add,map_mul,map_sub,map_pow,map_sum,
    map_natCast,map_ofNat,coe_evalRingHom]

theorem obstruction_nonzero [CharZero M] {k : ℕ} (hk : 2 ≤ k) (r : ℕ) {u : M} (hu : u ≠ 0) :
    obstruction (k : M) r u (u^2) (u^3) ≠ 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  let d : ℕ := 7*r*((n+1)*n)^2 + (n+2+2*r)^2*(n+1)^3
  have hd : 0 < d := by unfold d; positivity
  have he : obstruction ((↑(2+n)) : M) r u (u^2) (u^3) = (d : M)*u^6 := by
    unfold obstruction d
    push_cast
    ring
  rw [he]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ hu)

theorem polePolynomial_ne_zero [CharZero M] (hs : 2 ≤ s.card) (hx : Set.InjOn x ↑s) :
    polePolynomial s x ≠ 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  let u := eval (x i) (deleted s x i)
  have hu : u ≠ 0 := by
    simp only [u,deleted,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr
      fun h => (mem_erase.mp hj).1 (hx (mem_erase.mp hj).2 hi h.symm)
  have hz (j : Label) (hne : j ≠ i) : eval (x i) (deleted s x j) = 0 := by
    simp only [deleted,pointsPolynomial,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne,hi⟩) (sub_self _)
  have hh (n : ℕ) (hn : n ≠ 0) :
      ∑ j ∈ s, eval (x i) (deleted s x j)^n = u^n :=
    sum_eq_single_of_mem i hi fun j _ hne => by rw [hz j hne,zero_pow hn]
  have h₁ := hh 1 (by decide)
  simp only [pow_one] at h₁
  intro he
  have hem := pole_evaluation s x (x i)
  rw [h₁,hh 2 (by decide),hh 3 (by decide),he,eval_zero] at hem
  exact obstruction_nonzero hs sᶜ.card hu hem.symm

end Septic
