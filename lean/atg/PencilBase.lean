module

public import ProjectionDynamics

/-! A rational pencil gives an actual finite self-map of the projective
line. Its degree is obtained by pulling back to a transversal, independently
of the choice of transversal and of the degree on a fibre. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {p : space K}

structure PencilBase (f : space K ⟶ space K) (hc : IsClosed {p}) (d : ℕ)
    extends Projection hc where
  F : (punctured hc).toScheme ⟶ (punctured hc).toScheme
  restrict : F ≫ (punctured hc).ι = (punctured hc).ι ≫ f
  b : source K ⟶ source K
  base_over : b ≫ lineBase K = lineBase K
  commute : F ≫ map = map ≫ b
  polar : (b.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d)
  [finite : IsFinite b]
  [dominant : IsDominant b]
  degree_eq : letI := Line.integral_source K
              coverDegree b = d

attribute [instance] PencilBase.finite PencilBase.dominant

variable {f : space K ⟶ space K} {hc : IsClosed {p}} {d : ℕ}

theorem pencil_base (hf : f ≫ base K = base K) (hd : 0 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hc : IsClosed {p}) (hs : (⇑f) ⁻¹' {p} = {p}) (h : Pencil f p d) :
    Nonempty (PencilBase f hc d) := by
  have := Line.integral_source K
  obtain ⟨ρ⟩ := projection_exists hc
  obtain ⟨σ,hσ,_⟩ := ρ.transversal
  obtain ⟨F,hF,hFo⟩ := restrict_pencil hc f hf hs
  have hb := ρ.dynamics_over hFo hσ
  have he := ρ.dynamics_pull hF hσ hp
  have he' := degree_congr (lineBase K) (Line.source_dim K) he
  rw [Numeric.power_degree (lineBase K) (Line.source_dim K),lineBundle,
    degree_relO1_line,mul_one] at he'
  obtain ⟨hfin,hdom,hdeg⟩ := direction_degree _ hb d hd he'
  exact ⟨{
    toProjection := ρ
    F := F
    restrict := hF
    b := σ ≫ F ≫ ρ.map
    base_over := hb
    commute := ρ.commutes hF hFo hσ h
    polar := he
    finite := hfin
    dominant := hdom
    degree_eq := hdeg }⟩

theorem full_base [IsFinite f] (hf : f ≫ base K = base K) (hd : 0 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hc : IsClosed {p}) (hs : (⇑f) ⁻¹' {p} = {p})
    (ho : localIdeal f p 1 ≤ IsLocalRing.maximalIdeal ((space K).Os p)^d) :
    Nonempty (PencilBase f hc d) :=
  pencil_base hf hd hp hc hs (pencil_of_full f hf hp hc hs ho)

theorem PencilBase.unique (B : PencilBase f hc d) {g : source K ⟶ source K}
    (hg : B.F ≫ B.map = B.map ≫ g) : g = B.b := by
  obtain ⟨σ,hσ,_⟩ := B.toProjection.transversal
  have h := congrArg (σ ≫ ·) (hg.symm.trans B.commute)
  simpa only [← Category.assoc,hσ,Category.id_comp] using h

end DML.ProjectivePlane
