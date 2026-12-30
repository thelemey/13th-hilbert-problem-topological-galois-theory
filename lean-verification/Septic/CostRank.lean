import Septic.CostPrimeGenerators

/-! Записка 60. §3. Ограничения на все элементарные факторы дают ограничение на минимальное число образующих. -/
namespace Septic.Cost
open Finset Torus Module
open scoped Classical
variable {G : Type} [CommGroup G] [Finite G] {p d n : ℕ}

theorem proper_reduction {H : Subgroup G} (h : H ≠ ⊤) :
    ∃ (p : ℕ) (N : Subgroup G), p ∈ (Nat.card G).primeFactors ∧
      H ≤ N ∧ N ≠ ⊤ ∧ ∀ g, g^p ∈ N := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (mt Subgroup.index_eq_one.mp h)
  letI : Fact p.Prime := ⟨hp⟩
  let f := QuotientGroup.mk' H
  let g := powMonoidHom (α:=G ⧸ H) p
  let N := g.range.comap f
  refine ⟨p,N,Nat.mem_primeFactors.mpr ⟨hp,hd.trans H.index_dvd_card,Nat.card_pos.ne'⟩,?_,?_,?_⟩
  · intro a ha
    change f a ∈ g.range
    rw [show f a = 1 from (QuotientGroup.eq_one_iff _).mpr ha]
    exact g.range.one_mem
  · intro he
    have hu : Function.Surjective g := by
      intro a
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H a
      exact (show x ∈ N by rw [he];trivial)
    obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G:=G ⧸ H) p hd
    have hh : g a = 1 := by rw [show g a = a^p from rfl,← ha,pow_orderOf_eq_one]
    have hn := Finite.injective_iff_surjective.mpr hu (hh.trans (map_one g).symm)
    exact hp.ne_one (ha.symm.trans (orderOf_eq_one_iff.mpr hn))
  intro a
  exact (show f (a^p) ∈ g.range from ⟨f a,(map_pow f a p).symm⟩)

omit [Finite G] in
theorem recover_prime {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S)
    (x : ℕ → G) (N : Subgroup G) (hn : ∀ g, g^p ∈ N)
    (hx : (∏ q ∈ S, x q ^ (∏ j ∈ S.erase q, j)) ∈ N) : x p ∈ N := by
  let f := QuotientGroup.mk' N
  have he : f (∏ q ∈ S, x q ^ (∏ j ∈ S.erase q, j)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hx
  have hv (g) : orderOf (f g) ∣ p := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hn g)
  rw [map_prod,prod_eq_single_of_mem p hp] at he
  · rw [map_pow] at he
    have hc : p.Coprime (∏ j ∈ S.erase p, j) := by
      apply Nat.Coprime.prod_right
      intro j hj
      obtain ⟨h,h'⟩ := mem_erase.mp hj
      exact (Nat.coprime_primes (hS p hp) (hS j h')).mpr (Ne.symm h)
    exact (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes hc (hv _) (orderOf_dvd_iff_pow_eq_one.mpr he)))
  intro q _ hq
  rw [map_pow]
  exact orderOf_dvd_iff_pow_eq_one.mp ((hv _).trans
    (dvd_prod_of_mem id (mem_erase.mpr ⟨Ne.symm hq,hp⟩)))

theorem SmallQuotients.rank (h : SmallQuotients G d) : Group.rank G ≤ d := by
  let S := (Nat.card G).primeFactors
  have hs (q) (hq : q ∈ S) := (Nat.mem_primeFactors.mp hq).1
  have hh (q : ℕ) : ∃ x : Fin d → G, q ∈ S → ∀ H : Subgroup G, (∀ a, a^q ∈ H) →
      (∀ i, x i ∈ H) → H = ⊤ := by
    by_cases hq : q ∈ S
    · letI : Fact q.Prime := ⟨hs q hq⟩
      obtain ⟨x,hx⟩ := prime_generators h q
      exact ⟨x,fun _ => hx⟩
    exact ⟨1,fun h => (hq h).elim⟩
  choose x hx using hh
  let z (i : Fin d) := ∏ q ∈ S, x q i ^ (∏ j ∈ S.erase q, j)
  let T := univ.image z
  have ht : Subgroup.closure (T : Set G) = ⊤ := by
    by_contra hn
    obtain ⟨p,N,hp,hl,hu,hN⟩ := proper_reduction hn
    apply hu
    apply hx p hp N hN
    intro i
    apply recover_prime hs hp (fun q => x q i) N hN
    exact hl (Subgroup.subset_closure (show z i ∈ T from mem_image_of_mem z (mem_univ i)))
  exact (Group.rank_le ht).trans (card_image_le.trans (by simp))

end Septic.Cost
