import Septic.LogTest

/-! Записка 48, §6. Формула (6) как размерность образа двух
столбцов в факторе. Потеря ранга равносильна одной нетривиальной
линейной комбинации, принадлежащей W. -/
namespace Septic
open Module
variable {k M : Type} [Field k] [Field M] [Algebra k M]
    {W : Submodule M (Label → M)} {v : Label → M}

def pairColumn (v : Label → M) (a b : M) : Label → M :=
  fun i => a*v i + b*(v i)⁻¹

def pairProjection (W : Submodule M (Label → M)) (v : Label → M) :
    (Fin 2 → M) →ₗ[M] ((Label → M) ⧸ W) :=
  W.mkQ.comp (show (Fin 2 → M) →ₗ[M] (Label → M) from
    { toFun := fun x => pairColumn v (x 0) (x 1)
      map_add' := by intros;funext i;simp [pairColumn];ring
      map_smul' := by intros;funext i;simp [pairColumn];ring })

def DropsPair (W : Submodule M (Label → M)) (v : Label → M) :=
  ∃ a b : M, (a ≠ 0 ∨ b ≠ 0) ∧ pairColumn v a b ∈ W

theorem pair_projection_range (ho : 1 ∈ W) (v : Label → M) :
    LinearMap.range (pairProjection W v) = (logPlane v).map W.mkQ := by
  have h1 (b : M) : W.mkQ (b • 1) = 0 :=
    Submodule.Quotient.mk_eq_zero _ |>.mpr (W.smul_mem _ ho)
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨pairColumn v (x 0) (x 1),mem_logPlane.mpr ⟨x 1,0,x 0,fun i => by
      simp [pairColumn,add_comm]⟩,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,b,c,he⟩ := mem_logPlane.mp hy
    have hh : y = pairColumn v c a + b • 1 := by
      funext i
      simp [he,pairColumn]
      ring
    refine ⟨![c,a],?_⟩
    rw [hh,map_add,h1,add_zero];rfl

theorem pair_projection_drop :
    DropsPair W v ↔ LinearMap.ker (pairProjection W v) ≠ ⊥ := by
  constructor
  · rintro ⟨a,b,hn,hm⟩ h
    have hz : ![a,b] = (0 : Fin 2 → M) :=
      LinearMap.ker_eq_bot'.mp h _ ((Submodule.Quotient.mk_eq_zero W).mpr hm)
    exact hn.elim (fun ha => ha (congrFun hz 0)) (fun hb => hb (congrFun hz 1))
  · intro h
    obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    refine ⟨x 0,x 1,?_,(Submodule.Quotient.mk_eq_zero W).mp (LinearMap.mem_ker.mp hx)⟩
    by_contra! he
    apply hn
    ext i
    fin_cases i
    · exact he.1
    · exact he.2

theorem pair_rank [CharZero M] (ht : Algebra.trdeg k M = 3)
    (hi : Function.Injective v) (hn : ∀ i, v i ≠ 0) (hw : logSpan k v = W)
    (hd : finrank M W = 4) :
    crossRank k v = ↑(1 + finrank M (LinearMap.range (pairProjection W v))) := by
  have ho : 1 ∈ W := hw ▸ logSpan_one k v
  have he := rank_modulo (logPlane v) W
  rw [inf_comm,logPlane_rank hi hn] at he
  rw [log_rank ht hi hn,hw,hd,pair_projection_range ho]
  exact congrArg Nat.cast (by omega)

theorem pair_rank_cases [CharZero M] (ht : Algebra.trdeg k M = 3)
    (hi : Function.Injective v) (hn : ∀ i, v i ≠ 0) (hw : logSpan k v = W)
    (hd : finrank M W = 4) :
    (crossRank k v = 1 ∨ crossRank k v = 2 ∨ crossRank k v = 3) ∧
      (crossRank k v ≠ 3 ↔ DropsPair W v) := by
  have he := (pairProjection W v).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at he
  rw [pair_rank ht hi hn hw hd,pair_projection_drop,ne_eq,ne_eq,← Submodule.finrank_eq_zero]
  generalize finrank M (LinearMap.range (pairProjection W v)) = n at *
  generalize finrank M (LinearMap.ker (pairProjection W v)) = m at *
  have : n ≤ 2 := by omega
  interval_cases n <;> norm_num <;> omega

end Septic
