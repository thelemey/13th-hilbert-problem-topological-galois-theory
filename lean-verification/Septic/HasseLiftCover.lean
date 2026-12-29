import Septic.HasseResidueCover
import Septic.HasseSaturatedRoots

/-! Записка 55. §7. Поле всех вычетов равно полю упорядоченных корней. Получено согласованное действие всей S₇. -/
namespace Septic.HasseWitt
open IntermediateField Polynomial Module Equiv
open scoped Classical IntermediateField
variable {K M : Type} [Field K] [Field M] [Algebra K M]
    {a b c : K} {x : Label → M}
    (hx : RootLabels (algebraMap K M a) (algebraMap K M b) (algebraMap K M c) x)
    (hg : adjoin K (Set.range x) = ⊤)
variable [CharZero K] {V : ValuationSubring M} {k : Type} [Field k]
    [CharP k 17] [IsAlgClosed k] [Algebra k (Resid V)] {t : Resid V}
    (ht : Transcendental k t)
    (ha : Reduces V (algebraMap K M a) t)
    (hb : Reduces V (algebraMap K M b) t)
    (hc : Reduces V (algebraMap K M c) (t^6))
    (hbase : BaseResidue K k⟮t⟯ V) (hlift : BaseLifts K k⟮t⟯ V)

include hx hg ht ha hb hc hbase hlift

theorem lift_cover :
    finrank K M = 5040 ∧ finrank k⟮t⟯ (Resid V) = 5040 ∧
    ∃ (z : Label → Resid V) (σ : Perm Label ≃* (M ≃ₐ[K] M))
      (τ : Perm Label ≃* (Resid V ≃ₐ[k⟮t⟯] Resid V)),
      Cover k t z ∧ (∀ i, Reduces V (x i) (z i)) ∧
      (∀ g i, σ g (x i) = x (g i)) ∧ (∀ g i, τ g (z i) = z (g i)) ∧
      ∀ g w u, Reduces V w u → Reduces V (σ g w) (τ g u) := by
  obtain ⟨z,hz,hr⟩ := reduce_root_labels hx ha hb hc (family_separable ht)
  have hd := labeled_degree ht hr
  obtain ⟨hM,hs,hR⟩ := saturated_roots hx hg hbase hd
  have m : Cover k t z := ⟨ht,hr,hs⟩
  obtain ⟨τ,hτ⟩ := m.galois
  obtain ⟨σ,hσ,he⟩ := compatible_permutations hx hg hbase hlift hz hd
  exact ⟨hM,hR,z,σ,τ,m,hz,hσ,hτ,fun g => he g (τ g) (hτ g)⟩

end Septic.HasseWitt
