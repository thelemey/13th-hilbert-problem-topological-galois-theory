import Septic.TorusUpper
import Septic.TorusClosed

/-! Записка 57. §§1–2. Точная резольвентная степень для Pₙ при положительном n. -/
namespace Septic.Torus
open IntermediateField Descent
open scoped Classical IntermediateField
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {A B D E F K L : IntermediateField k Ω} {n m d : ℕ} {u v : List ℕ}

def LevelLE (K L : IntermediateField k Ω) (d : ℕ) : Prop :=
  ∃ E, Bounded K E d ∧ L ≤ E

theorem LevelLE.mono (h : LevelLE K L d) (he : d ≤ n) : LevelLE K L n := by
  obtain ⟨E,⟨u,hu,hr⟩,hl⟩ := h
  exact ⟨E,⟨u,fun i hi => (hu i hi).trans he,hr⟩,hl⟩

theorem move_zero [IsAlgClosed k] (h : Move E F 0) : F = E := by
  obtain ⟨D,_,ht,x,hx,rfl⟩ := h
  have he : Algebra.trdeg k D = 0 := by simpa using ht
  letI : Algebra.IsAlgebraic k D := trdeg_eq_zero_iff.mp he
  have hh := mem_algebraicClosure_iff.mpr (hx.isIntegral.trans_isAlgebraic k)
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k Ω)] at hh
  exact sup_eq_left.mpr (adjoin_simple_le_iff.mpr (bot_le (a:=E) hh))

theorem bounded_zero [IsAlgClosed k] (h : Bounded E F 0) : F = E := by
  obtain ⟨u,hu,hr⟩ := h
  induction hr with
  | nil => rfl
  | cons a _ ih =>
    exact (ih (fun i hi => hu i (List.mem_cons_of_mem _ hi))).trans
      (move_zero (a.mono (hu _ (List.mem_cons_self ..))))

theorem zero_iff [IsAlgClosed k] : LevelLE K L 0 ↔ L ≤ K := by
  constructor
  · rintro ⟨E,he,hl⟩
    rwa [bounded_zero he] at hl
  exact fun h => ⟨K,.refl _ _,h⟩

theorem level_one [IsAlgClosed k] [CharZero Ω] {x y : Fin n → Ω}
    (hi : AlgebraicIndependent k x) (hy : ∀ i, y i ^ 2 = x i) (hn : 0 < n) :
    LevelLE (generated k x) (generated k y) d ↔ 1 ≤ d := by
  constructor
  · intro h
    by_contra! hh
    have hz : d = 0 := by omega
    rw [hz,zero_iff] at h
    let i : Fin n := ⟨0,hn⟩
    have hm : y i ∈ generated k x := h (inside k y i).property
    exact square_free hi hy {i} (Finset.singleton_nonempty i) ⟨y i,hm⟩
      (by rw [Finset.prod_singleton];exact hy i)
  exact (show LevelLE (generated k x) (generated k y) 1 from one_argument hi hy).mono

end Septic.Torus
