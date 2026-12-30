import Septic.CongruenceLattice
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Записка 27, §2. Переход к меньшей открытой базе.
Используется только сюръективность на фундаментальных группах. -/
namespace Septic.Congruence
variable {G H A Q : Type} [Group G] [Group H] [Ring A] [Group Q]
    (ρ : G →* A) (q : G →* Q) (f : H →* G)

theorem star_comap (hf : Function.Surjective f) :
    star (ρ.comp f) (q.comp f) = (star ρ q).comap f := by
  let S := {g | q g = 1 ∨ IsNilpotent (ρ g-1)}
  have hk : f.ker ≤ Subgroup.closure (f ⁻¹' S) := by
    intro x hx
    apply Subgroup.subset_closure
    change q (f x) = 1 ∨ IsNilpotent (ρ (f x)-1)
    exact Or.inl (by rw [show f x = 1 from hx,map_one])
  have hs : f '' (f ⁻¹' S) = S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    intro hx
    obtain ⟨y,rfl⟩ := hf x
    exact ⟨y,hx,rfl⟩
  have he := Subgroup.comap_map_eq_self hk
  rw [MonoidHom.map_closure,hs] at he
  exact he.symm

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : G →* Matrix.GeneralLinearGroup ι ℤ)

theorem lattice_comap (hf : Function.Surjective f) :
    latticeStar (T.comp f) = (latticeStar T).comap f :=
  star_comap (integralAction T) (modThree T) f hf

theorem lattice_index (hf : Function.Surjective f) :
    (latticeStar (T.comp f)).index = (latticeStar T).index := by
  rw [lattice_comap f T hf,Subgroup.index_comap_of_surjective _ hf]

instance lattice_normal : (latticeStar T).Normal := (lattice_bound T).1

noncomputable def lattice_quotient (hf : Function.Surjective f) :
    (H ⧸ latticeStar (T.comp f)) ≃* (G ⧸ latticeStar T) := by
  let φ := (QuotientGroup.mk' (latticeStar T)).comp f
  have hφ : Function.Surjective φ := (QuotientGroup.mk'_surjective _).comp hf
  have hker : latticeStar (T.comp f) = φ.ker := by
    rw [lattice_comap f T hf]
    ext x
    change f x ∈ latticeStar T ↔ (QuotientGroup.mk' (latticeStar T)) (f x) = 1
    exact QuotientGroup.eq_one_iff _ |>.symm
  exact (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ)

theorem finite_range {Y : Type} {K : Subgroup G} (hi : K.FiniteIndex)
    (u : G → Y) (hu : ∀ g h, h ∈ K → u (g*h) = u g) : (Set.range u).Finite := by
  letI : K.FiniteIndex := hi
  apply (Set.finite_range fun q : G ⧸ K => u q.out).subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨h,hh⟩ := QuotientGroup.mk_out_eq_mul K g
  refine ⟨(g : G ⧸ K),?_⟩
  change u (QuotientGroup.mk g : G ⧸ K).out = u g
  rw [hh,hu g h h.property]

theorem vector_iff {v : ι → ℂ} :
    (Set.range fun g => onComplex T g v).Finite ↔
      ∀ g ∈ latticeStar T, onComplex T g v = v := by
  refine ⟨fun hv _ hg => finite_vector T hv hg,fun hv => ?_⟩
  apply finite_range (lattice_bound T).2.1
  intro g h hh
  rw [map_mul,Module.End.mul_apply,hv h hh]

theorem space_iff (W : Submodule ℂ (ι → ℂ)) :
    (Set.range fun g => onComplex T g '' (W : Set (ι → ℂ))).Finite ↔
      ∀ g ∈ latticeStar T, onComplex T g '' (W : Set (ι → ℂ)) = (W : Set (ι → ℂ)) := by
  refine ⟨fun hw _ hg => finite_space T W hw hg,fun hw => ?_⟩
  apply finite_range (lattice_bound T).2.1
  intro g h hh
  rw [image_mul,hw h hh]

theorem meridians {S : Set G} (hs : Subgroup.normalClosure S = ⊤)
    (hu : ∀ g ∈ S, IsNilpotent (integralAction T g-1)) :
    latticeStar T = ⊤ := by
  apply top_unique
  rw [← hs]
  apply Subgroup.normalClosure_le_normal
  intro x hx
  exact Subgroup.subset_closure (Or.inr (hu x hx))

end Septic.Congruence
