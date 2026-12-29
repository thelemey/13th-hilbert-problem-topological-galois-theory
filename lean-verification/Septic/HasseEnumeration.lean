import Septic.HasseIndex

/-! Записка 55. §4–5. Взаимная однозначность индексации таблицы, включая порядок показателей внутри миноров. -/
namespace Septic.HasseWitt
open Finset
variable {n : ℕ} {four : Bool} {data offset sets lookup : ℕ}

def decode (four : Bool) (x : ℕ) : Σ _ : Finset ℕ, ℕ :=
  ⟨selected four (subsetCode x),level x⟩

theorem decoded (h : indices data offset sets lookup n = true)
    (hs : basisCheck four offset sets = true) (i : Fin n) :
    decode four (codeAt data i.val) ∈ basisSet four ∧
    StrictMono (column four (subsetCode (codeAt data i.val))) := by
  obtain ⟨j,r,hj,_,hr,hl,_,he⟩ := index_read h i
  obtain ⟨hx,hm,hw⟩ := basis_spec hs hj
  rw [decode,he,hl,mem_basisSet]
  exact ⟨⟨hx,Nat.succ_pos _,hw ▸ Nat.succ_lt_succ hr⟩,hm⟩

theorem decoded_injective (h : indices data offset sets lookup n = true)
    (hs : basisCheck four offset sets = true) :
    Function.Injective (fun i : Fin n => decode four (codeAt data i.val)) := by
  intro i j e
  obtain ⟨a,r,ha,hi,_,hl,_,he⟩ := index_read h i
  obtain ⟨b,s,hb,hj,_,hl',_,he'⟩ := index_read h j
  have hh : selected four (subsetCode (codeAt data i.val)) =
      selected four (subsetCode (codeAt data j.val)) := congrArg Sigma.fst e
  have hk : level (codeAt data i.val) = level (codeAt data j.val) :=
    congrArg (fun p : Σ _ : Finset ℕ, ℕ => p.2) e
  rw [he,he'] at hh
  have hab := basis_unique hs ha hb hh
  apply Fin.ext
  rw [← hi,← hj,hab,show r = s by omega]

noncomputable def enumerate (h : indices data offset sets lookup n = true)
    (hs : basisCheck four offset sets = true) (hn : n = if four then 195 else 90) :
    Fin n ≃ ↥(basisSet four) :=
  Equiv.ofBijective (fun i => ⟨decode four (codeAt data i.val),(decoded h hs i).1⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ he => decoded_injective h hs (congrArg Subtype.val he),by
        rw [Fintype.card_fin,Fintype.card_coe,basis_card,hn]⟩)

theorem column_order (h : indices data offset sets lookup n = true)
    (hs : basisCheck four offset sets = true) (i : Fin n) :
    let x := codeAt data i.val
    let hI := ((mem_basisSet _ _).mp (decoded h hs i).1).1.2
    column four (subsetCode x) = ⇑((selected four (subsetCode x)).orderEmbOfFin hI) :=
  orderEmbOfFin_unique _ (fun j => mem_image.mpr ⟨j,mem_univ _,rfl⟩) (decoded h hs i).2

end Septic.HasseWitt
