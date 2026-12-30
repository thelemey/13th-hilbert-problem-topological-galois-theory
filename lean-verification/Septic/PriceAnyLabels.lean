import Septic.PriceSpecialField

/-! Записка 58. §4. Универсальная верхняя оценка для алгебры произвольного сепарабельного уравнения. -/
namespace Septic.Price
open Cost Torus Torus.Ultra Filter IntermediateField Descent
open scoped Classical Nat
variable {k M : Type} [Field k] [Field M] [Algebra k M] {K E : IntermediateField k M}
    {m n r : ℕ} {x y : Fin n → M}

variable [IsAlgClosed M] [CharZero k] [CharZero M]

theorem any_labels {d : ℕ} (hi : Function.Injective x) (hk : unorderedField k x ≤ K)
    (hd : 1 ≤ d) (hu : d ≤ n-2) :
    ∃ E : IntermediateField k M, K ≤ E ∧
      0 < extensionDegree K E ∧ extensionDegree K E ≤ (n-d-1)! ∧ Descends E x d := by
  obtain ⟨E,z,hl,hp,hb,hj,ht,hσ⟩ := bounded_labels hi hk hd hu
  refine ⟨E,hl,hp,hb,compress_action (hk.trans hl) hi hj ht ?_⟩
  intro σ
  obtain ⟨g,hg⟩ := root_permutation hi (hk.trans hl) σ
  exact ⟨g,hg,hσ σ g hg⟩

theorem any_degree {d : ℕ} (k : Type) [Field k] [Algebra k M] [CharZero k]
    (hi : Function.Injective x) (hd : 1 ≤ d) (hu : d ≤ n-2) :
    minimum k x d ≤ (n-d-1)! := by
  obtain ⟨E,he,hp,hb,hd⟩ := any_labels hi (le_refl (unorderedField k x)) hd hu
  exact (Nat.sInf_le (show extensionDegree (unorderedField k x) E ∈ degrees k x d from
    ⟨hp,E,he,rfl,hd⟩)).trans hb

end Septic.Price
