import Septic.NinetyPrimitive
import Septic.CurveAfterDrop
import Septic.SepticSigns
import Septic.SubfieldFG
import Septic.RelativeDegree

/-! Записка 52. Выбор поля двух параметров на текущей ступени. Степень 90 реализуется над регулярной базой. -/
namespace Septic.Ninety
open IntermediateField Module
open scoped Classical IntermediateField
variable {k E M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field E] [Field M] [Field Ω] [IsAlgClosed Ω]
    [Algebra k E] [Algebra k M] [Algebra k Ω] [Algebra E M] [Algebra E Ω]
    [Algebra M Ω] [IsScalarTower k E M] [IsScalarTower k E Ω] [IsScalarTower E M Ω]
    [IsGalois E M] (π : A7 ≃* (M ≃ₐ[E] M))

theorem surface [Algebra ℚ k] (hk : Cardinal.aleph0 ≤ Algebra.trdeg ℚ k)
    {l : k} (hl : Parameter l) (hf : (⊤ : IntermediateField k E).FG) (he : Algebra.trdeg k E = 3)
    (hm : HasCompression k π) :
    ∃ B : IntermediateField k E, Algebra.trdeg k B = 2 ∧ Primitive k B Ω π l := by
  obtain ⟨B,hb,hr,hn⟩ := (compression_iff_surface π he).mp hm
  let D := algebraicClosure B M
  obtain ⟨hd,hG,hgen,β,hβ⟩ := relative_full hr π hn
  have hf' : (⊤ : IntermediateField k D).FG :=
    fg_finite_extension (top_fg (subfield_fg hf B))
  have hs : Prescribed Ω l (π.trans β) := prescribed Ω _ hk hl hf'
  refine ⟨B,hb,?_⟩
  letI : IsScalarTower B M Ω := IsScalarTower.of_algebraMap_eq fun b =>
    IsScalarTower.algebraMap_apply E M Ω (b : E)
  exact primitive π hr hgen (fun g a => hβ (π g) a) hs

end Septic.Ninety
