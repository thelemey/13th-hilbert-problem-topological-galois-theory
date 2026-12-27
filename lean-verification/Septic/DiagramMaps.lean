import Septic.DiagramSystem
import Septic.DiagramCubic

/-! Записка 47. Система семи уравнений, определитель пучка
и сама кубика коммутируют с гомоморфизмами колец. -/
namespace Septic.Diagram
variable {R : Type} [CommRing R]
variable {S : Type} [CommRing S]

def mapForm (φ : R →+* S) (A : Form R) : Form S := fun i j => φ (A i j)

theorem input_map (φ : R →+* S) (x t : Seven R) :
    φ.mapMatrix (inputBlock x t) = inputBlock (φ ∘ x) (φ ∘ t) := by
  ext i j
  simp [inputBlock]

theorem input_det_map (φ : R →+* S) (x t : Seven R) :
    φ (inputBlock x t).det = (inputBlock (φ ∘ x) (φ ∘ t)).det := by
  rw [RingHom.map_det,input_map]

theorem atPair_map (φ : R →+* S) (A : Form R) (x t : R) :
    atPair (mapForm φ A) (φ x) (φ t) = φ (atPair A x t) := by
  simp [atPair,quad,specialize,transpose,mapForm]

theorem Fits.map {x t : Seven R} {a b : R} {A : Form R}
    (h : Fits x t a b A) (φ : R →+* S) :
    Fits (φ ∘ x) (φ ∘ t) (φ a) (φ b) (mapForm φ A) :=
  ⟨congrArg φ h.first,congrArg φ h.second,fun i =>
    (atPair_map _ _ _ _).trans ((congrArg φ (h.points i)).trans (map_zero φ))⟩

theorem determinant_map (φ : R →+* S) (A : Form R) :
    determinant (mapForm φ A) = φ (determinant A) := by
  simp [determinant,normal,mapForm]

theorem slope_map (φ : R →+* S) (A B : Form R) :
    slope (mapForm φ A) (mapForm φ B) = φ (slope A B) := by
  simp [slope,determinant,normal,mapForm]

theorem cubic_map (φ : R →+* S) (A B : Form R) :
    (cubic A B).map φ = cubic (mapForm φ A) (mapForm φ B) := by
  simp [cubic,determinant_map,slope_map]

end Septic.Diagram
