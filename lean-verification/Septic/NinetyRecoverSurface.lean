import Septic.NinetyRecoverPrimitive
import Septic.NinetySurface

/-! Записка 52. §8. Выбор разделяющей функции на двумерной базе и сечения для каждого заданного λ. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k E M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field E] [Field M] [Field Ω] [IsAlgClosed Ω]
    [Algebra k E] [Algebra k M] [Algebra k Ω] [Algebra E M] [Algebra E Ω]
    [Algebra M Ω] [IsScalarTower k E M] [IsScalarTower k E Ω] [IsScalarTower E M Ω]
    [IsGalois E M] (π : A7 ≃* (M ≃ₐ[E] M))
variable {K : IntermediateField k Ω}

set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem divisible_surface [CharZero Ω] [Algebra.IsAlgebraic K Ω]
    (hK : ∀ a ∈ K, ∃ m : M, algebraMap M Ω m = a) [Algebra ℚ k] (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    {l : k} (hl : Parameter l) (hf : (⊤ : IntermediateField k E).FG) (he : Algebra.trdeg k E = 3)
    (hm : HasCompression k π) :
    ∃ B : IntermediateField k E, Algebra.trdeg k B = 2 ∧ DivisiblePrimitive B K π l := by
  obtain ⟨B,hb,hr,hn⟩ := (compression_iff_surface π he).mp hm
  let D := algebraicClosure B M
  obtain ⟨hd,hG,hgen,β,hβ⟩ := relative_full hr π hn
  have hf' : (⊤ : IntermediateField k D).FG :=
    fg_finite_extension (top_fg (subfield_fg hf B))
  have ht : Algebra.Transcendental k B := trdeg_ne_zero_iff.mp (by rw [hb]; norm_num)
  obtain ⟨v,hv⟩ := Algebra.Transcendental.transcendental (R:=k) (A:=B)
  obtain ⟨q,hq,hs⟩ := separator (K:=K) (top_fg (subfield_fg hf B)) hv
  refine ⟨B,hb,?_⟩
  letI : IsScalarTower B M Ω := IsScalarTower.of_algebraMap_eq fun b =>
    IsScalarTower.algebraMap_apply E M Ω (b : E)
  letI : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k E Ω,IsScalarTower.algebraMap_apply k E M,
      IsScalarTower.algebraMap_apply E M Ω]
  letI : IsScalarTower k D Ω := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k M Ω,IsScalarTower.algebraMap_apply k D M,
      IsScalarTower.algebraMap_apply D M Ω]
  have hs' : WithRecovery K q l (π.trans β) := prescribed_recovery _ hq hk hl hf'
  exact divisible_primitive π hr hgen (fun g a => hβ (π g) a)
    (algebraicClosure.algebraicClosure_eq_bot B M) hK hs hs'

end Septic.Ninety
