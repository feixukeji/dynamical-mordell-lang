module

public import CanonicalFloor
public import SingularMarks
public import ExtensionDim

/-! A numerical form of the integral-point restriction. On a
resolution after passage to the algebraic closure, the canonical
degree plus the number of boundary points is at most zero. -/
@[expose] public noncomputable section
namespace DML.Marked
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {C : Scheme.{0}}
    (π : C ⟶ Sp k) [IsProjective π] [AlgebraicGeometry.IsIntegral C]
    (hdim : topologicalKrullDim C = 1)
include hdim

theorem two_marks {D : Set C} (sn : SNC π D) (hn : D ≠ Set.univ)
    (h : ¬ Big (logCanonical π D)) :
    D.Finite ∧ D.ncard ≤ 2 ∧ degree (canonical π) + (D.ncard : ℤ) ≤ 0 := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have hD := sn.isClosed
  have hcart := sn.nc.isCartier
  have hcut := cuts_boundary hcart
  have hne : boundarySection D ≠ 0 := by
    obtain ⟨x,hx⟩ := Set.nonempty_compl.mpr hn
    exact fun he => ((isUnit_boundarySection hD hcart).mpr hx).ne_zero (congrFun he x)
  have hz := finiteZeros π hdim.le hcut.reg hne
  have hcount : D.ncard ≤ zeros (boundarySection D) := by
    let F := hz.finite.toFinset
    have hsub : D ⊆ F := by
      intro x hx
      exact hz.finite.mem_toFinset.mpr fun he =>
        (isUnit_boundarySection hD hcart).mp ((vanishing_eq_zero x).mp he) hx
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset] at hle
    apply hle.trans
    change F.card ≤ ∑ᶠ x, (vanishing (boundarySection D) x).toNat
    rw [finsum_eq_sum_of_support_subset (s := F), Finset.card_eq_sum_ones]
    · refine Finset.sum_le_sum fun x hx => ?_
      exact ENat.toNat_pos (hz.finite.mem_toFinset.mp hx) (hz.length x).ne
    · exact fun x hx => hz.finite.mem_toFinset.mpr fun he => hx (congrArg ENat.toNat he)
  have hsm := sn.smooth
  have hd : SmoothN π 1 := ⟨hsm,fun x => by exact_mod_cast (π.rdim_eq_dim x).trans hdim⟩
  have hl := canonical_floor hd
  have hh : degree (logCanonical π D) ≤ 0 :=
    le_of_not_gt fun he => h (big_positive π hdim he)
  rw [logCanonical,degree_mul π hdim,degree_eq_zeros π hdim hcut.reg hne] at hh
  refine ⟨hz.finite.subset ?_,by omega,by omega⟩
  intro x hx he
  exact (isUnit_boundarySection hD hcart).mp ((vanishing_eq_zero x).mp he) hx

omit hdim in
theorem two_geometric_places {D : Set C} (hD : IsClosed D) (hn : D ≠ univ)
    (dim : topologicalKrullDim C = 1) (h : ¬ LogGeneral π D) :
    ∃ (Z : Scheme.{0}) (u : Z ⟶ C), Resolves π D u ∧
      topologicalKrullDim Z = 1 ∧ (⇑u ⁻¹' D).Finite ∧ (⇑u ⁻¹' D).ncard ≤ 2 ∧
      degree (canonical (u ≫ π)) + ((⇑u ⁻¹' D).ncard : ℤ) ≤ 0 := by
  have := IsProjective.isProper π
  obtain ⟨Z,u,hu⟩ := exists_resolves π hD hn
  have := hu.integral
  have := hu.projective
  have := hu.proper_comp
  have := hu.proper
  have := hu.birat.surjective
  have hd : topologicalKrullDim Z = 1 := by
    obtain ⟨V,g,ho,hdom,ho',hdm'⟩ := hu.birat
    have : Nonempty V := g.denseRange.nonempty
    have := isIntegral_of_isOpenImmersion g
    exact (dim_open (u ≫ π) g).symm.trans ((dim_open π (g ≫ u)).trans dim)
  have hne : ⇑u ⁻¹' D ≠ univ := fun e => hn (eq_univ_of_univ_subset fun x _ => by
    obtain ⟨z,rfl⟩ := u.surjective x
    exact e.ge (mem_univ z))
  exact ⟨Z,u,hu,hd,two_marks _ hd hu.snc hne (fun hb => h ⟨Z,u,hu,hb⟩)⟩

end DML.Marked
