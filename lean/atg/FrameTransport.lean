import FrameIndependence

/-! Base change of both local pullback identities and the coefficient
retraction at a closed point. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open DML.Extension
variable {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (e : Sp F ⟶ Sp K)
    {f : space K ⟶ space K} {g : space F ⟶ space F} {d : ℕ}
    (he : g ≫ dropPlane e = dropPlane e ≫ f)
    {l : Line K} {m : Line F} (hl : (⇑(dropPlane e)) ⁻¹' l.carrier = m.carrier)

omit [CharZero K] [CharZero F] [IsAlgClosed K] [IsAlgClosed F] in
theorem plane_residue_change (z : space F)
    (σ : (space K).Os (dropPlane e z) →+* K) [IsLocalHom σ]
    (hσ : ∀ k, σ ((base K).spOs (dropPlane e z) k) = k)
    (τ : (space F).Os z →+* F) [IsLocalHom τ] (hτ : ∀ k, τ ((base F).spOs z k) = k)
    (x : (space K).Os (dropPlane e z)) :
    τ ((dropPlane e).mapOs z x) = Sp.pre e (σ x) := by
  have hsp : (dropPlane e).mapOs z ((base K).spOs (dropPlane e z) (σ x)) =
      (base F).spOs z (Sp.pre e (σ x)) := by
    have h (k : K) : e.rawMap (Sp.raw k) = Sp.raw (Sp.pre e k) := by
      conv_lhs => rw [← Sp.map_pre e]
      exact Sp.rawMap_map (Sp.pre e) k
    rw [Scheme.Hom.spOs_apply,← Scheme.Hom.rawMap_apply,← Scheme.Hom.comp_spCoord,
      show dropPlane e ≫ base K = base F ≫ e from CategoryTheory.Limits.prod.map_fst ..]
    exact congrFun (by rw [Scheme.Hom.comp_spCoord]; exact congrArg (base F).rawMap (h (σ x)) :
      (base F ≫ e).spCoord (σ x) = (base F).spCoord (Sp.pre e (σ x))) z
  let a := x - (base K).spOs (dropPlane e z) (σ x)
  have ha : ¬ IsUnit a := fun h => (h.map σ).ne_zero (by simp [a,hσ])
  have hh : τ ((dropPlane e).mapOs z a) = 0 := by
    exact not_ne_iff.mp fun h => ha (IsUnit.of_map _ _ (IsUnit.of_map _ _ (isUnit_iff_ne_zero.mpr h)))
  unfold a at hh
  rwa [map_sub,hsp,map_sub,hτ,sub_eq_zero] at hh

include he hl in
theorem lift_frame {z : space F} (hc : IsClosed {z})
    (B : BoundaryFrame f l (dropPlane e z) d) :
    ∃ C : BoundaryFrame g m z d, C.periodic ↔ B.periodic := by
  let j := dropPlane e
  obtain ⟨n,hn⟩ := line_change e B.m
  have hne : m.carrier ≠ n.carrier := by
    intro hh
    apply B.different
    ext y
    obtain ⟨x,hx,_⟩ := Scheme.exists_preimage_of_isPullback (plane_square e) y
      (Classical.ofNonempty : Sp F) (Subsingleton.elim ..)
    subst y
    change x ∈ (⇑j) ⁻¹' l.carrier ↔ x ∈ (⇑j) ⁻¹' B.m.carrier
    unfold j
    rw [hl,hn,hh]
  have hreg (s) (hs : (hyperplane K).Reg s) : (hyperplane F).Reg (j.rawMap s) := by
    have hh := hs.pull j
    rw [show j.lineMap (hyperplane K) = hyperplane F from hyperplane_change e] at hh
    exact hh
  have hval (s : (space K).Raw) :
      g.rawMap (j.rawMap s) z = j.mapOs z (f.rawMap s (j z)) := by
    change g.rawMap (j.rawMap s) z = j.rawMap (f.rawMap s) z
    rw [← RingHom.comp_apply,← Scheme.Hom.comp_rawMap,← RingHom.comp_apply,
      ← Scheme.Hom.comp_rawMap,show g ≫ j = j ≫ f from he]
  obtain ⟨τ,ht,hτ⟩ := exists_stalk_coefficient_retraction (base F) z hc
  let C : BoundaryFrame g m z d :=
    ⟨n,hne,hl.le B.onLine,hn.le B.cross,j.rawMap B.s,j.rawMap B.t,
      hreg _ B.regS,hreg _ B.regT,
      fun y => ((not_congr (j.isUnit_rawMap B.s y)).trans (B.eqS _)).trans (Set.ext_iff.mp hl y),
      fun y => ((not_congr (j.isUnit_rawMap B.t y)).trans (B.eqT _)).trans (Set.ext_iff.mp hn y),
      j.mapOs z B.u,j.mapOs z B.a,j.mapOs z B.b,B.unitU.map _,B.unitA.map _,
      by rw [hval,B.pullS,map_mul,map_pow]; rfl,
      by rw [hval,B.pullT,map_add,map_mul,map_mul,map_pow]; rfl,τ,hτ⟩
  refine ⟨C,?_⟩
  have h := plane_residue_change e z B.σ B.coeff τ hτ
  change zeroCycle d (τ ((dropPlane e).mapOs z B.a)) (τ ((dropPlane e).mapOs z B.b))
    (τ ((dropPlane e).mapOs z B.u)) ↔ _
  rw [h,h,h]
  exact zeroCycle_change _ _ _ _ _

end DML.ProjectivePlane
