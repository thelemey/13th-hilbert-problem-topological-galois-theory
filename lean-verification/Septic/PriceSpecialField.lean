import Septic.PriceGenericCut
import Septic.CostCompression

/-! Записка 58. §4. Поле специализации и метки с тем же действием группы Галуа. -/
namespace Septic.Price
open Cost Torus Torus.Ultra Filter IntermediateField Descent
open scoped Classical Nat
variable {k M : Type} [Field k] [Field M] [Algebra k M] {K E : IntermediateField k M}
    {m n r : ℕ} {x y : Fin n → M}

variable [IsAlgClosed M] [CharZero k] [CharZero M]

theorem GoodCut.field (h : GoodCut y m) (hk : unorderedField k y ≤ K) :
    ∃ (t : Fin (m+1) → M) (E : IntermediateField k M), Sol y t ∧
      Function.Injective (cut t ∘ y) ∧ (∀ i, cut t (y i) ≠ 0) ∧ invSum (cut t ∘ y) ≠ 0 ∧
      K ≤ E ∧ (∀ j, t j ∈ E) ∧ 0 < extensionDegree K E ∧ extensionDegree K E ≤ m ! := by
  obtain ⟨hi,⟨f⟩,s,hs,hj,hn,hu⟩ := h
  have he := orbit_degree (K:=K) (t:=s) (P:=fun t => Sol y t) f
    (fun σ => hs.conjugate hi hk σ)
  rw [Fintype.card_perm,Fintype.card_fin] at he
  let L := adjoin K (Set.range s)
  refine ⟨s,L.restrictScalars k,hs,hj,hn,hu,?_,?_,?_⟩
  · exact fun a ha => L.algebraMap_mem (⟨a,ha⟩ : K)
  · exact fun j => subset_adjoin K _ (Set.mem_range_self j)
  rw [degree_restrict]
  exact he

omit [CharZero M] [CharZero k] [IsAlgClosed M] in
theorem transform_equivariant {a : Fin n → M} (ha : ∀ i, a i ∈ K) (σ : M ≃ₐ[K] M)
    (g : Equiv.Perm (Fin n)) (hg : ∀ i, σ (x i) = x (g i)) (i) :
    σ (Torus.transform x a i) = Torus.transform x a (g i) := by
  have he (j) : σ (a j) = a j := σ.commutes (⟨a j,ha j⟩ : K)
  simp only [Torus.transform,map_sum,map_mul,map_pow,hg,he]

set_option maxHeartbeats 650000 in
theorem bounded_labels {d : ℕ} (hi : Function.Injective x) (hk : unorderedField k x ≤ K)
    (hd : 1 ≤ d) (hu : d ≤ n-2) :
    ∃ (E : IntermediateField k M) (z : Fin n → M), K ≤ E ∧
      0 < extensionDegree K E ∧ extensionDegree K E ≤ (n-d-1)! ∧
      Function.Injective z ∧ Algebra.trdeg k (unorderedField k z) ≤ d ∧
      ∀ (σ : M ≃ₐ[E] M) (g : Equiv.Perm (Fin n)), (∀ i, σ (x i) = x (g i)) →
        ∀ i, σ (z i) = z (g i) := by
  let m := n-d-1
  have he : n = m + (d+1) := by unfold m;omega
  let e : Fin m ⊕ Fin (d+1) ≃ Fin n := finSumFinEquiv.trans (finCongr he.symm)
  obtain ⟨a,ha,hg⟩ := generic_cut K hi e (by omega) (by omega)
  have hy := (transform_field hk hi ha hg.1).1
  obtain ⟨t,E,hs,hj,hn,hw,hl,ht,hp,hb⟩ := hg.field hy
  refine ⟨E,Cost.normalized (cut t ∘ Torus.transform x a),hl,hp,hb,normalized_injective hj hw,
    normalized_trdeg k hd he hs.2 hn hw,?_⟩
  intro σ g hσ
  let f := σ.toRingEquiv.toRingHom
  have hf : f ∘ t = t := funext fun j => σ.commutes (⟨_,ht j⟩ : E)
  refine normalized_action (x:=cut t ∘ Torus.transform x a) f g ?_
  intro i
  have h₀ : f (Torus.transform x a i) = Torus.transform x a (g i) :=
    transform_equivariant (fun j => hl (ha j)) σ g hσ i
  rw [Function.comp_apply,cut_map,hf,h₀]
  rfl

end Septic.Price
