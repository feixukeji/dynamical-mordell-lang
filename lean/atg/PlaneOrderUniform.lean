import QuadraticField
import ChainDefect

/-! Uniformity (U) for the projective plane under concrete geometric
conditions. The period and the start of the periodic tail are uniform
over all rational starting points. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification


open DML.Graph DML.Extension IsLocalRing

variable {E F : Type} [Field E] [CharZero E] [Field F] [CharZero F]
    [Algebra E F] [Algebra.IsAlgebraic E F] [IsAlgClosed F]
    (fg : (⊤ : IntermediateField ℚ E).FG)
    (f : space E ⟶ space E) [IsFinite f] [IsDominant f] (hf : f ≫ base E = base E)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ d))
    (g : space F ⟶ space F) (hg : g ≫ base F = base F)
    (he : g ≫ dropPlane (Sp.map (algebraMap E F)) = dropPlane (Sp.map (algebraMap E F)) ≫ f)
    {x : space F} (hx : x ∈ primes g) (hi : Function.Injective (fun n : ℕ => (⇑g)^[n] x))

include fg hf hd hp hg he hx hi

theorem full_order_uniform (hall : ∀ z ∈ maximalCycles g d,
    localIdeal g z 1 ≤ maximalIdeal ((space F).Os z)^d) :
    ∀ Y : Set (space E), IsClosed Y → Uniform f (rational (base E)) Y := by
  apply plane_uniform_of_no_chain fg (algebraic_trdeg E F).symm (algebraMap E F)
    f hf hd hp g hg he
  intro chain
  obtain ⟨z,hz,hne⟩ := (show GrowingChain g from chain).order_defect hg hd
    (change_weight f hp _ g he) hx hi
  exact hne (hall z hz)

theorem preserved_pencil_uniform {p : space F} (hc : IsClosed {p}) (h : Pencil g p d)
    (hn : NoInvariantLines g) :
    ∀ Y : Set (space E), IsClosed Y → Uniform f (rational (base E)) Y :=
  plane_uniform_of_no_chain fg (algebraic_trdeg E F).symm (algebraMap E F)
    f hf hd hp g hg he (exclude_preserved_pencil hg hd (change_weight f hp _ g he)
      hc h hn hx hi)

omit hd hp in
theorem quadratic_uniform (hp₂ : (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ 2))
    (hfix : ∀ p ∈ maximalCycles g 2, g p = p)
    (hn : ∀ l : Line F, (⇑g) ⁻¹' l.carrier ≠ l.carrier) :
    ∀ Y : Set (space E), IsClosed Y → Uniform f (rational (base E)) Y := by
  apply full_order_uniform fg f hf (by decide) hp₂ g hg he hx hi
  intro z hz
  by_contra hne
  have := integral F
  have gp := change_weight f hp₂ _ g he
  obtain ⟨_,_,_⟩ := wandering_map_data (base F) (surface F) g hg (ample F) (by decide) gp hi
  obtain ⟨m,_,hm⟩ := quadratic_defect g hg gp hz (hfix z hz) hne
  exact hn m hm

end DML.ProjectivePlane
