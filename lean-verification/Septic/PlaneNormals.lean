import Septic.BranchOrbit

/-! Записка 47, лемма 5. Ни одна из девяти нормалей при
свободных метках не лежит в плоскости du = 0. -/
namespace Septic.Diagram
variable {k M : Type} [Field k] [Field M] [Algebra k M] {d : Fin 3 → Derivation k M M}
    {a b c : M} {x T : Label → M} {U W : Form M} {z : Row M}
variable {u : M}

structure OnPlane (d : Fin 3 → Derivation k M M) (u : M) (U W : Form M) (z : Row M) : Prop where
  s : ∀ i, pairing (gradientRow d u) (familyS d U W z i) ≠ 0
  r : ∀ i, pairing (gradientRow d u) (familyR d U W z i) ≠ 0
  j : ∀ i l, i ≠ l → pairing (gradientRow d u)
    (normal (jacobian d (familyJ U W z) i) (jacobian d (familyJ U W z) l)) ≠ 0

theorem BranchOrbit.onPlane (h : BranchOrbit d u U W z)
    (hn : NonzeroJacobians d U W z) (hu : gradientRow d u ≠ 0) : OnPlane d u U W z := by
  constructor
  · intro i he
    obtain ⟨l,hl⟩ := some_pairing hn.s hu
    obtain ⟨φ,e,hi,hf,hs,_⟩ := h i l
    have hh := congrArg φ he
    rw [pairing_map,hf,hs,hi,map_zero] at hh
    exact hl hh
  · intro i he
    obtain ⟨l,hl⟩ := some_pairing hn.r hu
    obtain ⟨φ,e,hi,hf,_,hr,_⟩ := h i l
    have hh := congrArg φ he
    rw [pairing_map,hf,hr,hi,map_zero] at hh
    exact hl hh
  · intro i l hil he
    obtain ⟨p,q,hpq,hq⟩ := some_normal hn.j hu
    obtain ⟨a,hai,hal⟩ := complement i l hil
    obtain ⟨b,hbp,hbq⟩ := complement p q hpq
    obtain ⟨φ,e,ha,hf,_,_,hj⟩ := h a b
    have hh := congrArg φ he
    rw [pairing_map,hf,normal_map,hj,hj,map_zero] at hh
    subst b
    rcases other_two (e a) (e i) (e l) p q (e.injective.ne hai) (e.injective.ne hal)
        (e.injective.ne hil) hbp hbq hpq with ⟨hi,hl⟩|⟨hi,hl⟩
    · rw [hi,hl] at hh
      exact hq hh
    · rw [hi,hl,pairing_swap,neg_eq_zero] at hh
      exact hq hh

end Septic.Diagram
