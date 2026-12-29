import Septic.WildStart
import Septic.HasseIsolatedConclusion

/-! Записка 56. §4. Начальные данные при изолированной паре вычетов. -/
namespace Septic.Wild
open IntermediateField HasseWitt
open scoped IntermediateField
variable {K A Ω : Type} [Field K] [Field A] [Field Ω] [Algebra K Ω] [Algebra A Ω]
    [Algebra K A] [IsScalarTower K A Ω] [IsAlgClosed Ω] [CharZero Ω] [CharZero A]
    {W : ValuationSubring Ω} {k : Type} [Field k] [IsAlgClosed k]
    [Algebra k (Resid W)] [CharP (Resid W) 17] {t : Resid W}
    {a : A} {b c : Ω} {x : Label → Ω} {D : IntermediateField K Ω} {l : K}

theorem isolated_start [FiniteDimensional A A⟮b,c⟯]
    (ht : Transcendental k t) (ha : Reduces W (algebraMap A Ω a) t)
    (hb : Reduces W b t) (hc : Reduces W c (t^6)) (hl : Reduces W (algebraMap K Ω l) 14)
    (hbase : BaseResidue A k⟮t⟯ W) (hlift : BaseLifts A k⟮t⟯ W)
    (h : IsolatedPair A W b c t (t^6)) (hx : RootLabels (algebraMap A Ω a) b c x)
    (hd : D ≤ A⟮b,c⟯.restrictScalars K)
    (hs : ∀ d ∈ D, d ∈ W → ∃ v : k, Reduces W d (algebraMap k (Resid W) v)) :
    Starts D W (algebraMap A Ω a) b c x l := by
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
  exact start_of_place (U:=U) (A:=u) (B:=v) (C:=w) ht hl ha hb hc he hu hx hd hs

end Septic.Wild
