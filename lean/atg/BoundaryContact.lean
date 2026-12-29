module

public import BranchVanishing
public import PlaceFibres

/-! Each contact order on the stable tail is proportional to the
degree of its layer. In particular the minimum contact tends to
infinity, even if there are two places with very different orders. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace NormalizedChain
variable {f : X ⟶ X} (c : NormalizedChain π f) {D : Set X} {s : X.Raw} {H : X.Line}
    (hs : H.Reg s) (he : ∀ z, ¬ IsUnit (s z) ↔ z ∈ D) (hoff : ∀ i, c.x i ∉ D)

def contact (s : X.Raw) (i : ℕ) (z : c.E i) : ℤ :=
  ((vanishing ((c.ν i).rawMap s) z).toNat : ℤ)

include he hoff in
omit [IsAlgClosed K] [CharZero K] in
theorem section_nonzero (i : ℕ) : (c.ν i).rawMap s ≠ 0 := by
  have h : IsUnit (s (c.ν i (genericPoint _))) := by
    rw [show c.ν i (genericPoint _) = c.x i from (c.curves i).generic]
    exact of_not_not (fun hn => hoff i ((he _).mp hn))
  exact fun eq => (((c.ν i).isUnit_rawMap s _).mpr h).ne_zero (congrFun eq _)

include hs he hoff in
omit [IsAlgClosed K] [CharZero K] in
theorem contact_pos (i : ℕ) {z : c.E i} (hz : z ∈ c.places D i) :
    0 < c.contact s i z := by
  have := IsProjective.isProper (c.base i)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (c.base i)
  have hz' : ¬ IsUnit ((c.ν i).rawMap s z) := fun h =>
    (he _).mpr hz (((c.ν i).isUnit_rawMap s _).mp h)
  have hv := finiteZeros (c.base i) (dim_curve (c.curves i).smooth).le (hs.pull (c.ν i))
    (c.section_nonzero he hoff i)
  unfold contact
  exact_mod_cast (ENat.toNat_pos (fun e => hz' ((vanishing_eq_zero z).mp e))
    (hv.length z).ne)

variable {d : ℕ} {u : X.Rawˣ} (hu : f.rawMap s = u.val * s^d)

include hs he hoff hu in
omit [IsAlgClosed K] [CharZero K] in
theorem contact_step (i : ℕ) (z : c.E (i+1))
    (hlen : localLength (c.step i) z = (coverDegree (c.step i) : ℕ∞)) :
    (coverDegree (c.step i) : ℤ) * c.contact s i (c.step i z) =
      (d:ℤ) * c.contact s (i+1) z := by
  have hi := (c.curves i).smooth
  have hj := (c.curves (i+1)).smooth
  have := hi.smooth
  have := hj.smooth
  have : Flat (c.step i) := (c.step i).flat_of_smooth_lqf (c.base (i+1)) (c.base i)
    (fun x => by rw [hi.rdim,hj.rdim])
  have hn := (reg_ne_zero_iff (hs.pull (c.ν (i+1))) z).mp (c.section_nonzero he hoff _)
  have h := pull_vanishing (c.step i) ((c.ν i).rawMap s) z
  have eq : (c.step i).rawMap ((c.ν i).rawMap s) = (c.ν (i+1)).rawMap (f.rawMap s) := by
    have h' := congrArg (fun m => Scheme.Hom.rawMap m s) (c.comm i)
    rw [Scheme.Hom.comp_rawMap (c.step i) (c.ν i),Scheme.Hom.comp_rawMap (c.ν (i+1)) f] at h'
    exact h'
  rw [hlen,eq,hu,map_mul,map_pow,unit_vanishing _ _ _ ((u.isUnit.map _).apply z),
    power_vanishing _ _ hn] at h
  have h' := congrArg ENat.toNat h
  simp only [ENat.toNat_mul,ENat.toNat_natCast] at h'
  unfold contact
  rw [mul_comm (coverDegree _ : ℤ)]
  exact_mod_cast h'.symm

end NormalizedChain
end DML.Ramification
