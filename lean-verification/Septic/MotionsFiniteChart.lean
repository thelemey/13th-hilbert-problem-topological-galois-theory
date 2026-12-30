import Septic.MotionsFiniteTargets

/-! Записка 61. §8. Один постоянный выбор знаменателя на исходных корнях и на целых критических слоях, в том числе в бесконечности. -/
namespace Septic.Motions
open Polynomial
open scoped Classical
variable {M : Type} [Field M] {R P Q L : M[X]}
variable {k : Type} [Field k] [Algebra k M] {D : Derivation k M M} {f U : M[X]}
variable {n m : ℕ}
variable {x : Fin n → M} {w : M}
variable {d : ℕ}
variable {a b c e : M} {i j l : Fin n}
variable {Ω : Type} [Field Ω] [Algebra M Ω]

noncomputable def avoid (p : M) (P Q : M[X]) := P - C p * Q

theorem avoid_degree (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) (p : M) :
    (avoid p P Q).natDegree ≤ d := by
  refine (natDegree_sub_le _ _).trans (max_le hp (natDegree_mul_le.trans ?_))
  rwa [natDegree_C,zero_add]

theorem avoid_coprime (hc : IsCoprime P Q) (p : M) : IsCoprime Q (avoid p P Q) := by
  have hh := combine_coprime (a:=0) (b:=1) (c:=1) (e:= -p) hc (by simp)
  simpa [avoid,combine,sub_eq_add_neg] using hh

theorem constant_chart (k : Type) [Field k] [Infinite k] [Algebra k M] {s : Set Ω}
    (hs : s.Finite) (hc : IsCoprime P Q) (hq : Q ≠ 0) :
    ∃ p : k, (∀ u ∈ s, aeval u (avoid (algebraMap k M p) P Q) ≠ 0) ∧
      Q.natDegree ≤ (avoid (algebraMap k M p) P Q).natDegree := by
  let j := algebraMap M Ω
  let e := (algebraMap M Ω).comp (algebraMap k M)
  let t := P.coeff Q.natDegree / Q.coeff Q.natDegree
  let bad (u : Ω) := aeval u P / aeval u Q
  have he : Function.Injective e := j.injective.comp (algebraMap k M).injective
  obtain ⟨p,hp⟩ := (((hs.image bad).insert (j t)).preimage he.injOn).exists_notMem
  refine ⟨p,?_,?_⟩
  · intro u hu hz
    rw [avoid,map_sub,map_mul,aeval_C,sub_eq_zero] at hz
    have hn : aeval u Q ≠ 0 := by
      intro hq'
      apply (aeval_ne_zero_of_isCoprime hc u).resolve_right (not_not.mpr hq')
      rw [hz,hq',mul_zero]
    apply hp
    exact Set.mem_insert_of_mem _ ⟨u,hu,(div_eq_iff hn).mpr hz⟩
  apply le_natDegree_of_ne_zero
  intro hz
  rw [avoid,coeff_sub,coeff_C_mul,sub_eq_zero] at hz
  have hn : Q.coeff Q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have ht : t = algebraMap k M p := (div_eq_iff hn).mpr hz
  apply hp
  exact Or.inl (congrArg j ht.symm)

end Septic.Motions
