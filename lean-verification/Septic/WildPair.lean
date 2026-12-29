import Septic.WildStatement
import Septic.HassePairTheorem

/-! Записка 56. §§1, 4. Теорема 1 для пары b−a, c−a⁶. Одно место работает для всех подполей алгебраического замыкания пары. -/
namespace Septic.Wild
open Finset Module IntermediateField HasseWitt Descent
open scoped Classical IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω]
    {D : IntermediateField K Ω} {W : ValuationSubring Ω}
    {x : Label → Ω} {l : K} {a b c : Ω}

variable [CharZero K] {r : K} (hr : r^2 = 21) (hi : AlgebraicIndependent K ![a,b,c])
    (hx : RootLabels a b c x)

include hr hi hx

set_option maxHeartbeats 600000 in
theorem pair_towers :
    ∃ V : ValuationSubring Ω, CharP (Resid V) 17 ∧
      Reduces V (algebraMap K Ω ((3+2*r)/9)) 14 ∧
      ∀ D : IntermediateField K Ω, D ≤ pairClosure K (b-a) (c-a^6) →
        TowerResult D V a b c x ((3+2*r)/9) := by
  let F := pairClosure K (b-a) (c-a^6)
  letI : IsAlgClosed F := pair_closed
  let U := F⟮a⟯.restrictScalars K
  have hc : coeffField K a b c ≤ U := coeff_in_pair pair_subset
  have hm (i : Fin 3) : ![a,b,c] i ∈ U := hc (subset_adjoin K _ (Set.mem_range_self i))
  let A : U := ⟨a,hm 0⟩
  let B : U := ⟨b,hm 1⟩
  let C : U := ⟨c,hm 2⟩
  obtain ⟨V,t,hv,hl,ha,hb,hc',hk,ht,hbase,hlift⟩ :=
    pair_specialization (F:=F) hr hi (fun s => pair_algebraic.mp s.property)
  refine ⟨V,hv,hl,fun D hd => ?_⟩
  have hD : D ≤ U := hd.trans (show F ≤ U from fun z hz =>
    F⟮a⟯.algebraMap_mem (⟨z,hz⟩ : F))
  have hs := start_of_place (U:=U) (A:=A) (B:=B) (C:=C) ht hl ha hb hc' hbase hlift
    hx hD (constants hd)
  exact hs.result hx

end Septic.Wild
