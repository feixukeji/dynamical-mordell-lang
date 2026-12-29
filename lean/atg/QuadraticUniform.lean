import QuadraticOriginal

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

omit hd hp in
theorem quadratic_no_curve_uniform (hp₂ : (f.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ 2))
    (hnc : ¬ InvariantCurve g) :
    ∀ Y : Set (space E), IsClosed Y → Uniform f (rational (base E)) Y := by
  have := integral F
  have gp := change_weight f hp₂ _ g he
  obtain ⟨_,_,_⟩ := wandering_map_data (base F) (surface F) g hg (ample F) (by decide) gp hi
  exact full_order_uniform fg f hf (by decide) hp₂ g hg he hx hi
    (fun _ hm => maximal_quadratic_full hg gp hnc hm)

end DML.ProjectivePlane
