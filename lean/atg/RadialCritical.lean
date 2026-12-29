module

public import RadialFactors
public import RadialTarget
public import RadialCoprime

/-! A critical prime meeting the vertex is a member of the pencil.
The radial derivation acts on the image prime because its lift is
a unit multiple of itself and ramification kills the transverse jet. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {p : space K}
open IsLocalRing

variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hc : IsClosed {p}) (h : Pencil f p d) (hfix : f p = p)

include hc h

set_option maxHeartbeats 600000 in
theorem critical_ray (hf : f ≫ base K = base K) {z : space K}
    (hz : z ∈ primes f) (hp : p ∈ closure {z}) :
    ∃ l : Line K, p ∈ l.carrier ∧ z ∈ l.carrier := by
  have := integral K
  have := (base K).isRegularLocalRing p
  have := IsRegularLocalRing.uniqueFactorizationMonoid ((space K).Os p)
  obtain ⟨u⟩ := PencilFrame.exists_frame hc
  obtain ⟨D,r⟩ := u.operator hc
  have hs := pencil_singleton hc h
  have he : f p = p := hs.ge (mem_singleton _)
  let φ := germ f p he
  have hne (c : K) : φ u.X + (base K).spOs p c * φ u.Y ≠ 0 := by
    rw [u.pull_form he hf]
    apply (map_ne_zero_iff _ (germ_injective f p he)).mpr
    exact fun eq => u.simple hc (Or.inl one_ne_zero : (1:K) ≠ 0 ∨ c ≠ 0)
      (by rw [eq]; exact zero_mem _)
  obtain ⟨α,β,hn,hmem⟩ := r.image_line φ (germ_base f hf p he)
    (germ_no_common_prime f p hc he hs u.X u.Y u.gen) hne
    (fun c q hq hd => u.radial_factor hc h he r c q hq (by rw [← u.pull_form he hf]; exact hd))
    (P z p hp) (radial_comap_ne_bot hc h hz.1 hp he)
    (germ_derivative_mem_P f hf hp he hz r.rule)
  exact u.pull_direction hc h he hn hp (by rw [u.at_vertex]; exact hmem)

end DML.ProjectivePlane
