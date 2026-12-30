import Septic.TorusFourier

/-! Записка 57. §4. Различимость меток и оценка числа параметров через число циклов. -/
namespace Septic.Torus
open Finset IntermediateField
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {n p m t : ℕ} [NeZero p] (e : Fin n ≃ Tracks p m t)
    (χ : RootCharacter k p) {x : Fin n → Ω}

theorem frequency_derivative (D : Derivation k Ω Ω) (j : Fin m)
    (hd : ∀ i, D (x i) = if i = e.symm (.inl (j,0)) then 1 else 0)
    (l : Fin m) (r : ZMod p) :
    D (frequency e χ x l r) = if l = j then 1 else 0 := by
  simp only [frequency,map_sum,Derivation.leibniz,hd,D.map_algebraMap,smul_eq_mul,
    mul_zero,add_zero,e.symm.injective.eq_iff,Sum.inl.injEq,Prod.mk.injEq]
  by_cases he : l = j
  · simp [he,mul_ite,χ.zero]
  simp [he]

theorem signals_injective [CharZero Ω] (hi : AlgebraicIndependent k x) :
    Function.Injective (signals e χ x) := by
  obtain ⟨D,hD⟩ := coordinates_of_independent hi
  let d (j : Fin m) := D (e.symm (.inl (j,0)))
  have hd (j l : Fin m) (a : ZMod p) :
      d j (signals e χ x (e.symm (.inl (l,a)))) =
        if l = j then algebraMap k Ω (χ.val a) else 0 := by
    rw [signal_cycle,Derivation.leibniz,frequency_derivative e χ (d j) j (fun i => hD i _),
      Derivation.map_algebraMap,smul_eq_mul,smul_eq_mul]
    split <;> simp
  have hn (j : Fin m) (a : ZMod p) (l : Fin t) :
      signals e χ x (e.symm (.inl (j,a))) ≠ signals e χ x (e.symm (.inr l)) := by
    intro he
    have hh := congrArg (d j) he
    rw [hd,if_pos rfl,signal_tail,Derivation.map_natCast] at hh
    exact (χ.lift Ω).nonzero a hh
  intro i i' h
  obtain ⟨⟨j,a⟩|l,rfl⟩ := e.symm.surjective i <;>
    obtain ⟨⟨j',a'⟩|l',rfl⟩ := e.symm.surjective i'
  · have hh := congrArg (d j) h
    rw [hd,if_pos rfl,hd] at hh
    by_cases he : j' = j
    · subst j'
      rw [if_pos rfl] at hh
      rw [(χ.lift Ω).inj hh]
    rw [if_neg he] at hh
    exact False.elim ((χ.lift Ω).nonzero a hh)
  · exact False.elim (hn _ _ _ h)
  · exact False.elim (hn _ _ _ h.symm)
  rw [signal_tail,signal_tail] at h
  rw [show l = l' from Fin.ext (Nat.cast_injective h)]

theorem signals_bound (x : Fin n → Ω) :
    Algebra.trdeg k (unorderedField k (signals e χ x)) ≤ m := by
  let z := fun j => frequency e χ x j 1
  let U := generated k z
  have hu (i : Fin n) : signals e χ x i ∈ U := by
    obtain ⟨⟨j,a⟩|l,rfl⟩ := e.symm.surjective i
    · rw [signal_cycle]
      exact U.mul_mem (U.algebraMap_mem _) (inside k z j).property
    rw [signal_tail]
    exact U.natCast_mem _
  have he : unorderedField k (signals e χ x) ≤ U :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr (points_coeff_mem hu))
  apply (trdeg_le_of_injective (inclusion he) (inclusion he).injective).trans
  simpa using trdeg_generators k z

end Septic.Torus
