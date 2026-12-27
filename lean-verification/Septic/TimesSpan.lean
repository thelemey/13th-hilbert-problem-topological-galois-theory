import Septic.SplitLattice

/-! Записка 48. Умножение пространства на z до и после
расщепления. Критерий одномерности пересечения в размерности семь. -/
namespace Septic
open Module
open scoped TensorProduct
variable {E A M : Type} [Field E] [Field A] [Field M] [Algebra E A] [Algebra E M]
    (σ : Label ↪ (A →ₐ[E] M))
variable {R : Type} [CommRing R] [Algebra E R]

def timesSpan (z : R) (W : Submodule E R) := W.map (LinearMap.mul E R z)

def overlap (z : R) (W : Submodule E R) := W ⊓ timesSpan z W

theorem mem_timesSpan {z h : R} {W : Submodule E R} :
    h ∈ timesSpan z W ↔ ∃ w ∈ W, z*w = h := Iff.rfl

theorem timesSpan_rank {z : R} (hi : Function.Injective (fun w => z*w)) (W : Submodule E R) :
    finrank E (timesSpan z W) = finrank E W := by
  have he : Function.Injective ((LinearMap.mul E R z).domRestrict W) :=
    fun _ _ h => Subtype.ext (hi h)
  rw [timesSpan,← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj he]

theorem overlap_one [FiniteDimensional E R] {z : R} {W : Submodule E R}
    (hi : Function.Injective (fun w => z*w)) (hd : finrank E R = 7) (hw : finrank E W = 4) :
    finrank E (overlap z W) = 1 ↔ W ⊔ timesSpan z W = ⊤ := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq W (timesSpan z W)
  rw [timesSpan_rank hi,hw] at he
  unfold overlap
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    omega
  · intro h
    rw [h,finrank_top] at he
    omega

theorem splitSpan_times (z : A) (W : Submodule E A) :
    splitSpan σ (timesSpan z W) = timesSpan (slots σ z) (splitSpan σ W) := by
  rw [timesSpan,timesSpan,splitSpan,splitSpan,Submodule.map_span]
  apply congrArg (Submodule.span M)
  ext w
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,funext fun i => (map_mul (σ i) z a).symm⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,funext fun i => map_mul (σ i) z a⟩

theorem splitSpan_overlap [FiniteDimensional E A] (hd : finrank E A = 7) (z : A)
    (W : Submodule E A) : splitSpan σ (overlap z W) = overlap (slots σ z) (splitSpan σ W) := by
  rw [overlap,overlap,splitSpan_inf σ hd,splitSpan_times]

end Septic
