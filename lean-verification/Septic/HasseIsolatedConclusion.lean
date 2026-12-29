import Septic.HasseTracePair
import Septic.HasseRestrictSpecialization
import Septic.HasseSpecializationTest

/-! Записка 55. §§6–7. Достаточность единственности сопряжённой пары в выбранном остаточном классе. -/
namespace Septic.HasseWitt
open IntermediateField
open scoped IntermediateField
variable {K A Ω : Type} [Field K] [Field A] [Field Ω] [Algebra K Ω] [Algebra A Ω]
    [Algebra K A] [IsScalarTower K A Ω] [IsAlgClosed Ω] [CharZero Ω] [CharZero A]
    {W : ValuationSubring Ω} {k : Type} [Field k] [IsAlgClosed k]
    [Algebra k (Resid W)] [CharP (Resid W) 17] {t : Resid W}
    {a : A} {b c : Ω} {x : Label → Ω} {D : IntermediateField K Ω} {l : K}

theorem isolated_conclusion [FiniteDimensional A A⟮b,c⟯]
    (ht : Transcendental k t) (ha : Reduces W (algebraMap A Ω a) t)
    (hb : Reduces W b t) (hc : Reduces W c (t^6)) (hl : Reduces W (algebraMap K Ω l) 14)
    (hbase : BaseResidue A k⟮t⟯ W) (hlift : BaseLifts A k⟮t⟯ W)
    (h : IsolatedPair A W b c t (t^6)) (hx : RootLabels (algebraMap A Ω a) b c x)
    (hd : D ≤ A⟮b,c⟯.restrictScalars K) :
    Conclusion (algebraMap A Ω a) b c x
      (orientedBase K (algebraMap A Ω a) b c x ⊔ D) (algebraMap K Ω l) := by
  let B := A⟮b,c⟯
  let U := B.restrictScalars K
  let u := algebraMap A B a
  let v : B := ⟨b,subset_adjoin A _ (Set.mem_insert _ _)⟩
  let w : B := ⟨c,subset_adjoin A _ (Set.mem_insert_of_mem _ rfl)⟩
  letI : Infinite k⟮t⟯ := Infinite.of_injective _ (algebraMap k k⟮t⟯).injective
  have he := hbase.of_isolated hlift hb hc ⟨a,ha⟩ ⟨a^6,by rw [map_pow];exact ha.pow 6⟩ h
  have hu : BaseLifts B k⟮t⟯ W := by
    intro r
    obtain ⟨z,hz⟩ := hlift r
    exact ⟨algebraMap A B z,hz⟩
  have hv : Specializes Ω u v w (algebraMap K U l) :=
    ⟨W,k,inferInstance,inferInstance,inferInstance,inferInstance,t,ht,hl,ha,hb,hc,he,hu⟩
  exact Specializes.conclusion (U:=U) (A:=u) (B:=v) (C:=w) (l:=l)
    (hv.restrict (labelField U x)) hx hd

end Septic.HasseWitt
