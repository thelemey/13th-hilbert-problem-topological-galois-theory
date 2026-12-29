import Septic.WildStabilizer

/-! Записка 56. §5. Подъём каждого остаточного корня и спуск его вычета к конечной базе. -/
namespace Septic.Wild
open IsLocalRing HasseWitt
variable {E M : Type} [Field E] [Field M] [Algebra E M]
    {V : ValuationSubring M} {x : Label → M} {a b c : M} {u v w : Resid V}

variable {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosed Ω]

theorem residual_split (ha : Reduces V a u) (hb : Reduces V b v) (hc : Reduces V c w)
    (hs : ∀ y : Ω, f (algebraMap M Ω a) (algebraMap M Ω b) (algebraMap M Ω c) y = 0 →
      ∃ d : E, algebraMap M Ω (algebraMap E M d) = y)
    (z : Resid V) (hz : f u v w z = 0) :
    ∃ d : E, Reduces V (algebraMap E M d) z := by
  obtain ⟨W,j,hj⟩ := extend_ring Ω V
  obtain ⟨A,hA,hA'⟩ := hj.map ha
  obtain ⟨B,hB,hB'⟩ := hj.map hb
  obtain ⟨C,hC,hC'⟩ := hj.map hc
  have he : f (IsLocalRing.residue W A) (IsLocalRing.residue W B)
      (IsLocalRing.residue W C) (j z) = 0 := by
    rw [hA',hB',hC']
    simpa [f] using congrArg j hz
  obtain ⟨Y,hY,hY'⟩ := Diagram.lift_septic_root A B C he
  rw [hA,hB,hC] at hY
  obtain ⟨d,hd⟩ := hs _ hY
  exact ⟨d,hj.descend ⟨Y,hd.symm,hY'⟩⟩

end Septic.Wild
