import Septic.PlacesPatch

/-! Записка 59. §4. Ограничение нормирований непрерывно, единичный вычет задаёт открыто-замкнутое условие. -/
namespace Septic.Places
open HasseWitt Set Topology
open scoped Classical
variable {K Ω : Type} [Field K] [Field Ω]

theorem mem_clopen (x : Ω) : IsClopen {V : ValuationSubring Ω | x ∈ V} := by
  have he : {V : ValuationSubring Ω | x ∈ V} =
      (fun V => bits V x) ⁻¹' {true} := by ext V;simp
  rw [he]
  exact (isClopen_discrete _).preimage ((continuous_apply x).comp embedding_bits.continuous)

theorem restrict_continuous [Algebra K Ω] :
    Continuous (restrictPlace K : ValuationSubring Ω → ValuationSubring K) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro x
  have he : (fun V : ValuationSubring Ω => bits (restrictPlace K V) x) =
      fun V => bits V (algebraMap K Ω x) := by
    funext V
    apply Bool.eq_iff_iff.mpr
    rw [bits_iff,bits_iff]
    rfl
  change Continuous (fun V : ValuationSubring Ω => bits (restrictPlace K V) x)
  rw [he]
  exact (continuous_apply _).comp embedding_bits.continuous

theorem zero_iff {z : Ω} {V : ValuationSubring Ω} :
    Reduces V z 0 ↔ z = 0 ∨ z⁻¹ ∉ V := by
  by_cases hz : z = 0
  · subst z
    exact iff_of_true (Reduces.zero V) (Or.inl rfl)
  rw [or_iff_right hz]
  constructor
  · intro h hi
    have hh := h.mul (show Reduces V z⁻¹ (IsLocalRing.residue V ⟨_,hi⟩) from ⟨_,rfl,rfl⟩)
    rw [mul_inv_cancel₀ hz,zero_mul] at hh
    exact zero_ne_one (hh.unique (Reduces.one V))
  intro hi
  let a : V := ⟨z,(V.mem_or_inv_mem z).resolve_right hi⟩
  have hh : Reduces V z (IsLocalRing.residue V a) := ⟨a,rfl,rfl⟩
  refine ⟨a,rfl,?_⟩
  by_contra hn
  obtain ⟨b,hb,_⟩ := hh.inv hn
  exact hi (hb ▸ b.property)

theorem zero_clopen (z : Ω) : IsClopen {V : ValuationSubring Ω | Reduces V z 0} := by
  by_cases h : z = 0
  · have he : {V : ValuationSubring Ω | Reduces V z 0} = univ := by
      ext V
      simp [zero_iff,h]
    rw [he]
    exact isClopen_univ
  simp only [zero_iff,h,false_or]
  exact (mem_clopen z⁻¹).compl

theorem one_clopen (z : Ω) : IsClopen {V : ValuationSubring Ω | Reduces V z 1} := by
  have he (V : ValuationSubring Ω) : Reduces V z 1 ↔ Reduces V (z-1) 0 :=
    ⟨fun h => by simpa only [sub_self] using h.sub (Reduces.one V),
      fun h => by simpa only [sub_add_cancel,zero_add] using h.add (Reduces.one V)⟩
  simp_rw [he]
  exact zero_clopen _

end Septic.Places
