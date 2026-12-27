import Septic.RestrictionRank
import Septic.QuadraticVelocity
import Septic.QuadraticZero

/-! Записка 48, §2. Пространство W и касательная плоскость
после деления скорости в каждой координате на значение метки. -/
namespace Septic
open Module IntermediateField
variable {k M : Type} [Field k] [Field M] [Algebra k M] {v z : Label → M}

noncomputable def logSpeed (k : Type) [Field k] [Algebra k M] (v : Label → M) :
    Derivation k M M →ₗ[M] (Label → M) where
  toFun d i := d (v i)/v i
  map_add' d e := by funext i; simp [add_div]
  map_smul' a d := by funext i; simp [mul_div_assoc]

noncomputable def logSpan (k : Type) [Field k] [Algebra k M] (v : Label → M) :=
  LinearMap.range (logSpeed k v) ⊔ Submodule.span M {1}

def logTriple (v : Label → M) : (Fin 3 → M) →ₗ[M] (Label → M) where
  toFun p i := p 0*(v i)⁻¹ + p 1 + p 2*v i
  map_add' p q := by funext i; simp; ring
  map_smul' a p := by funext i; simp; ring

def logPlane (v : Label → M) := LinearMap.range (logTriple v)

theorem mem_logSpan {w : Label → M} :
    w ∈ logSpan k v ↔ ∃ (d : Derivation k M M) (a : M), ∀ i, w i = d (v i)/v i + a := by
  rw [logSpan,Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨d,rfl⟩,b,hb,rfl⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hb
    exact ⟨d,a,fun i => by simp [logSpeed]⟩
  · rintro ⟨d,a,he⟩
    refine ⟨_,⟨d,rfl⟩,a • 1,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,?_⟩
    funext i
    simp [he,logSpeed]

theorem mem_logPlane {w : Label → M} :
    w ∈ logPlane v ↔ ∃ a b c : M, ∀ i, w i = a*(v i)⁻¹ + b + c*v i := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p 0,p 1,p 2,fun _ => rfl⟩
  · rintro ⟨a,b,c,h⟩
    exact ⟨![a,b,c],funext fun i => (h i).symm⟩

theorem logPlane_one (v : Label → M) : 1 ∈ logPlane v :=
  mem_logPlane.mpr ⟨0,1,0,by simp⟩

theorem logSpan_one (k : Type) [Field k] [Algebra k M] (v : Label → M) : 1 ∈ logSpan k v :=
  mem_logSpan.mpr ⟨0,1,by simp⟩

theorem logPlane_rank (hi : Function.Injective v) (hn : ∀ i, v i ≠ 0) :
    finrank M (logPlane v) = 3 := by
  have he : LinearMap.ker (logTriple v) = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr ?_
    intro p hp
    have hh (i) : p 0 + p 1*v i + p 2*v i^2 = 0 := by
      have h := congrFun hp i
      change p 0*(v i)⁻¹ + p 1 + p 2*v i = 0 at h
      have hi' := hn i
      field_simp at h
      linear_combination h
    obtain ⟨h0,h1,h2⟩ := quadratic_zero hi hh
    funext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have hh := (logTriple v).finrank_range_add_finrank_ker
  rw [he,finrank_bot,add_zero,finrank_pi,Fintype.card_fin] at hh
  exact hh

end Septic
