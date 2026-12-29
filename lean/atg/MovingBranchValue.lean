import OriginalMarkedChain

/-! The induced map on the residues is a polynomial of degree d. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

omit [CharZero K] in
theorem moving_branch_value_step {f : space K ⟶ space K} (hf : f ≫ base K = base K)
    {C D : Scheme.{0}} (ν : C ⟶ space K) (μ : D ⟶ space K)
    [IsProjective (μ ≫ base K)] (u : C ⟶ D) (hu : u ≫ μ = ν ≫ f)
    (z : C) [IsDomain (C.Os z)] (hz : IsClosed {u z}) {p : space K}
    (hc : IsClosed {p}) (hp : ν z = p)
    {s t t' : (space K).Raw} {d : ℕ} {v : (space K).Rawˣ} (hs : f.rawMap s = v.val * s^d)
    (hn : ν.rawMap s z ≠ 0)
    {a b : (space K).Os p} (ht : f.rawMap t' p = a*t p^d + s p*b)
    (σ : (space K).Os p →+* K) [IsLocalHom σ] (hσ : ∀ k, σ ((base K).spOs p k) = k)
    {x y : K} (hx : BranchValue ν s t d z x) (hy : BranchValue μ s t' d (u z) y) :
    y = (σ a*x + σ b)^d / σ (v.val p) := by
  subst p
  obtain ⟨r,α,_,hα,hr,rfl⟩ := hx
  obtain ⟨q,β,_,hβ,hq,rfl⟩ := hy
  have hν : α.comp (ν.mapOs z) = σ := by
    apply residue_unique (base K) _ hc _ _ _ hσ
    intro k
    simpa only [RingHom.comp_apply,Scheme.Hom.spOs_apply,Scheme.Hom.comp_spCoord,Scheme.Hom.rawMap_apply] using hα k
  have hμ : α.comp (u.mapOs z) = β := by
    apply residue_unique (μ ≫ base K) _ hz _ _ _ hβ
    intro k
    have hb : u ≫ μ ≫ base K = ν ≫ base K := by rw [← Category.assoc,hu,Category.assoc,hf]
    have hh := hα k
    rw [← hb,Scheme.Hom.spOs_apply,Scheme.Hom.comp_spCoord u] at hh
    exact hh
  have raw (w : (space K).Raw) :
      u.mapOs z (μ.rawMap w (u z)) = ν.mapOs z (f.rawMap w (ν z)) := by
    have e := congrArg (fun g => Scheme.Hom.rawMap g w) hu
    rw [Scheme.Hom.comp_rawMap u μ, Scheme.Hom.comp_rawMap ν f] at e
    exact congrFun e z
  have heq : (ν.mapOs z a * r + ν.mapOs z b)^d =
      u.mapOs z q * ν.mapOs z (v.val (ν z)) := by
    apply mul_left_cancel₀ (pow_ne_zero d hn)
    have ht' := congrArg (u.mapOs z) hq
    simp only [map_pow,map_mul,raw,ht,hs,Pi.mul_apply,Pi.pow_apply,map_add] at ht'
    simp only [Scheme.Hom.rawMap_apply] at hr hn ⊢
    rw [hr] at ht'
    rw [show ν.mapOs z a * (ν.mapOs z (s (ν z)) * r) +
        ν.mapOs z (s (ν z)) * ν.mapOs z b =
        ν.mapOs z (s (ν z)) * (ν.mapOs z a * r + ν.mapOs z b) by ring,mul_pow] at ht'
    rw [ht']
    ring
  apply (eq_div_iff ((v.isUnit.apply (ν z)).map σ).ne_zero).mpr
  rw [← hν,← hμ]
  simpa only [map_mul,map_pow,map_add,RingHom.comp_apply] using congrArg α heq.symm

end DML.ProjectivePlane
