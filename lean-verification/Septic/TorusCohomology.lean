import Mathlib.FieldTheory.KrullTopology

/-! Записка 57. §5. Первые когомологии с постоянными коэффициентами как классы непрерывных гомоморфизмов по сопряжению. -/
namespace Septic.Torus
open IntermediateField
open scoped Classical Topology
variable {K M G : Type} [Field K] [Field M] [Algebra K M] [Group G]

/-- Непрерывность в дискретную группу записана через открытое ядро. -/
def Cocycles (K M G : Type) [Field K] [Field M] [Algebra K M] [Group G] :=
  {f : (M ≃ₐ[K] M) →* G // IsOpen (f.ker : Set (M ≃ₐ[K] M))}

namespace Cocycles

instance : One (Cocycles K M G) where
  one := ⟨1,by
    have hh : ((1 : (M ≃ₐ[K] M) →* G).ker : Set (M ≃ₐ[K] M)) = Set.univ :=
      Set.eq_univ_of_forall fun _ => MonoidHom.mem_ker.mpr rfl
    rw [hh];exact isOpen_univ⟩

def conjugacy : Setoid (Cocycles K M G) where
  r f g := ∃ a : G, ∀ h, g.val h = a * f.val h * a⁻¹
  iseqv := by
    refine ⟨fun f => ⟨1,fun h => by simp⟩,?_,?_⟩
    · rintro f g ⟨a,ha⟩
      exact ⟨a⁻¹,fun h => by rw [ha];group⟩
    rintro f g u ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨b*a,fun h => by rw [hb,ha];group⟩

end Cocycles

def HOne (K M G : Type) [Field K] [Field M] [Algebra K M] [Group G] :=
  Quotient (Cocycles.conjugacy (K:=K) (M:=M) (G:=G))

def classOf (f : Cocycles K M G) : HOne K M G := Quotient.mk _ f

instance : One (HOne K M G) where
  one := classOf 1

theorem class_trivial (f : Cocycles K M G) : classOf f = 1 ↔ ∀ h, f.val h = 1 := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Quotient.exact (show classOf (1 : Cocycles K M G) = classOf f from h.symm)
    intro g
    have he : f.val g = a * 1 * a⁻¹ := ha g
    simpa using he
  intro h
  exact Quotient.sound (show ∃ a : G, ∀ g, (1:G) = a * f.val g * a⁻¹ from
    ⟨1,fun g => by simp [h g]⟩)

theorem hOne_nontrivial : Nontrivial (HOne K M G) ↔ ∃ f : Cocycles K M G, ∃ g, f.val g ≠ 1 := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := exists_ne (1 : HOne K M G)
    obtain ⟨f,rfl⟩ := Quotient.exists_rep c
    exact ⟨f,not_forall.mp (mt (class_trivial f).mpr hc)⟩
  rintro ⟨f,g,hg⟩
  exact ⟨classOf f,1,fun he => hg ((class_trivial f).mp he g)⟩

end Septic.Torus
