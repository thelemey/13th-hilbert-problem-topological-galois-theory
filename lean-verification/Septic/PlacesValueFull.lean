import Septic.PlacesValueRelation
import Septic.PlacesFamily
import Septic.TwoParameters

/-! Записка 59. §3. В первом поколении реализуется каждое значение из алгебраического замыкания. -/
namespace Septic.Places
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra K Ω]
open Polynomial Finset
variable {V : ValuationSubring Ω} {z : Ω}

theorem power_root (k : Type) [Field k] [Algebra k K] [IsAlgClosed Ω] (b : K)
    {n : ℕ} (hn : 0 < n) :
    ∃ y ∈ generation k K Ω, y^n = algebraMap K Ω b := by
  let a (_ : Fin 1) := b
  let D := adjoin k (Set.range a)
  have hd : Algebra.trdeg k D < 3 := by
    refine (trdeg_generators k a).trans_lt ?_
    rw [Cardinal.mk_fin]
    norm_num
  let t : D := ⟨b,subset_adjoin k _ (Set.mem_range_self (0 : Fin 1))⟩
  let T := algebraicClosure D Ω
  letI : IsAlgClosed T := IsAlgClosure.isAlgClosed D
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap D T t) hn
  have hl : piece Ω (⟨D,hd⟩ : Argument k K) ≤ generation k K Ω := le_iSup (piece Ω) _
  refine ⟨y.val,hl (subset_adjoin K _ (mem_algebraicClosure_iff.mp y.property)),?_⟩
  exact congrArg Subtype.val hy

theorem value_full (k K : Type) [Field k] [Field K] [Algebra k K] [Algebra K Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] (V : ValuationSubring Ω) (z : Ω) :
    ∃ y ∈ generation k K Ω, V.valuation y = V.valuation z := by
  by_cases hz : z = 0
  · exact ⟨0,zero_mem _,by rw [hz]⟩
  obtain ⟨n,b,hn,he⟩ := value_power V hz (Algebra.IsAlgebraic.isAlgebraic (R:=K) z)
  obtain ⟨y,hy,hh⟩ := power_root (Ω:=Ω) k b hn
  refine ⟨y,hy,(pow_left_inj₀ zero_le' zero_le' hn.ne').mp ?_⟩
  rw [← map_pow,hh,he]

end Septic.Places
