import Septic.HasseJacobianEquation
import Septic.HasseIsolatedConclusion

/-! Записка 55. §6. Достаточность невырожденности Якоби в вычетах. -/
namespace Septic.HasseWitt
open IntermediateField
open scoped IntermediateField
variable {K A Ω : Type} [Field K] [Field A] [Field Ω] [Algebra K Ω] [Algebra A Ω]
    [Algebra K A] [IsScalarTower K A Ω] [IsAlgClosed Ω] [CharZero Ω] [CharZero A]
    {W : ValuationSubring Ω} {k : Type} [Field k] [IsAlgClosed k]
    [Algebra k (Resid W)] [CharP (Resid W) 17] {t : Resid W}
    {a : A} {b c : Ω} {x : Label → Ω} {D : IntermediateField K Ω} {l : K}

theorem jacobian_conclusion {p q m n : Resid W}
    (ht : Transcendental k t) (ha : Reduces W (algebraMap A Ω a) t)
    (hb : Reduces W b t) (hc : Reduces W c (t^6)) (hl : Reduces W (algebraMap K Ω l) 14)
    (hbase : BaseResidue A k⟮t⟯ W) (hlift : BaseLifts A k⟮t⟯ W)
    (h₁ : JacobianRow A W b c t (t^6) p q) (h₂ : JacobianRow A W b c t (t^6) m n)
    (hdet : p*n - q*m ≠ 0) (hx : RootLabels (algebraMap A Ω a) b c x)
    (hd : D ≤ A⟮b,c⟯.restrictScalars K) :
    Conclusion (algebraMap A Ω a) b c x
      (orientedBase K (algebraMap A Ω a) b c x ⊔ D) (algebraMap K Ω l) := by
  letI := h₁.finite h₂ hdet
  exact isolated_conclusion ht ha hb hc hl hbase hlift (h₁.isolated h₂ hdet) hx hd

end Septic.HasseWitt
