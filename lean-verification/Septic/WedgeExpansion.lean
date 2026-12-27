import Septic.Wedge

/-! Записка 40, §2. Однородность и полное разложение внешнего
произведения дифференциалов линейной комбинации. -/
namespace Septic
open scoped KaehlerDifferential

variable {k M : Type} [Field k] [Field M] [Algebra k M] {r n : ℕ}

noncomputable abbrev Forms (k M : Type) [Field k] [Field M] [Algebra k M] (r : ℕ) :=
  ↥(⋀[M]^r Ω[M⁄k])

theorem wedge_multiscale (c : Fin r → k) (v : Fin r → M) :
    wedge k (fun i => c i • v i) = (∏ i, c i) • wedge k v := by
  let L := (exteriorPower.ιMulti M r (M := Ω[M⁄k])).toMultilinearMap
  have hh := L.map_smul_univ (fun i => algebraMap k M (c i))
    (KaehlerDifferential.D k M ∘ v)
  rw [← map_prod,IsScalarTower.algebraMap_smul] at hh
  simp only [IsScalarTower.algebraMap_smul,Function.comp_apply] at hh
  simpa only [wedge,Function.comp_def,Derivation.map_smul] using hh

theorem wedge_scale (c : k) (v : Fin r → M) :
    wedge k (fun i => c • v i) = (c^r) • wedge k v := by
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    wedge_multiscale (fun _ => c) v

theorem wedge_expansion (c : Fin n → k) (v : Fin r → Fin n → M) :
    wedge k (fun i => ∑ j, c j • v i j) =
      ∑ s : Fin r → Fin n, (∏ i, c (s i)) • wedge k (fun i => v i (s i)) := by
  let L := (exteriorPower.ιMulti M r (M := Ω[M⁄k])).toMultilinearMap
  have hh := L.map_sum (fun (i : Fin r) (j : Fin n) => KaehlerDifferential.D k M (c j • v i j))
  refine Eq.trans ?_ (hh.trans ?_)
  · simp only [wedge,Function.comp_def,map_sum]
    rfl
  · exact Finset.sum_congr rfl fun s _ => wedge_multiscale (fun i => c (s i))
      (fun i => v i (s i))

end Septic
