import Septic.HasseRestrictBase
import Septic.HasseSpecialization

/-! Записка 55. §6. Достаточно построить хорошую специализацию в алгебраически замкнутом надполе. -/
namespace Septic.HasseWitt
open IntermediateField
open scoped IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem Specializes.restrict (M : Type) [Field M] [Algebra K M] [Algebra M Ω]
    [IsScalarTower K M Ω] {a b c l : K} (h : Specializes Ω a b c l) :
    Specializes M a b c l := by
  obtain ⟨W,k,_,_,_,_,t,ht,hl,ha,hb,hc,hbase,hlift⟩ := h
  obtain ⟨V,j,hj⟩ := restrict_place M W
  obtain ⟨f,hf⟩ := hj.lift_constants hlift
  letI := f.toAlgebra
  have hp : CharP (Resid V) 17 := by
    letI := j.toAlgebra
    exact residue_characteristic (V:=W) (Resid V)
  rw [IsScalarTower.algebraMap_apply K M Ω] at ha hb hc hl
  obtain ⟨s,hs,he⟩ := hj.preimage ha
  obtain ⟨ht',hbase',hlift'⟩ := hj.restrict_base hf he ht hbase hlift
  refine ⟨V,k,inferInstance,inferInstance,inferInstance,hp,s,ht',?_,hs,?_,?_,hbase',hlift'⟩
  · apply hj.descend
    rwa [map_ofNat]
  · apply hj.descend
    rwa [he]
  apply hj.descend
  rwa [map_pow,he]

end Septic.HasseWitt
