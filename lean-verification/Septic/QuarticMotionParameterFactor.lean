import Septic.QuarticMotionDeepIdeal

/-! Записка 62. §8. Конечное разложение по генератору кокасательного пространства. -/
namespace Septic.QuarticMotion
open scoped Classical
variable {R : Type} [CommRing R] {h q x : R} {I : Ideal R}

variable [IsDomain R] [IsNoetherianRing R]

theorem parameter_factor (hh : h ≠ 0) (hi : h ∈ I) (hq : q-1 ∈ I) (hp : I ≠ ⊤)
    (hd : ∀ a ∈ I, h ∣ q*a) (hx : x ≠ 0) :
    ∃ (n : ℕ) (b : R), b ∉ I ∧ q^n*x = h^n*b := by
  have hn : ∃ n : ℕ, ¬ h^n ∣ q^n*x := by
    by_contra! ha
    exact hx (deep_zero hh hi hq hp ha)
  have he := Nat.find_spec hn
  have hm := Nat.find_min hn
  cases hN : Nat.find hn with
  | zero =>
    rw [hN] at he
    exact (he (by simp)).elim
  | succ n =>
    obtain ⟨b,hb⟩ := not_not.mp (hm (show n < Nat.find hn by rw [hN];exact Nat.lt_succ_self _))
    refine ⟨n,b,?_,hb⟩
    intro ht
    obtain ⟨a,ha⟩ := hd b ht
    apply he
    refine ⟨a,?_⟩
    rw [hN,pow_succ',pow_succ, mul_assoc,hb,mul_assoc (h^n),← ha]
    ring

open scoped Pointwise in
theorem cotangent_factor (hh : h ≠ 0) (hi : h ∈ I) (hp : I ≠ ⊤)
    (hd : I ≤ Ideal.span {h} ⊔ I • I) (hx : x ≠ 0) :
    ∃ (q : R) (n : ℕ) (b : R), q-1 ∈ I ∧ b ∉ I ∧ q^n*x = h^n*b := by
  obtain ⟨q,hq,hl⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I:=I) (N':=I) (IsNoetherian.noetherian _) le_rfl hd
  have he (a : R) (ha : a ∈ I) : h ∣ q*a :=
    Ideal.mem_span_singleton.mp (hl (Submodule.smul_mem_pointwise_smul a q I ha))
  obtain ⟨n,b,hb,ht⟩ := parameter_factor hh hi hq hp he hx
  exact ⟨q,n,b,hq,hb,ht⟩

end Septic.QuarticMotion
