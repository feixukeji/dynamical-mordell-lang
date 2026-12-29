module
public import SectionChart
public import TransversalLine
public import JacobianPrime

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem section_zero_curve {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {d : ℕ} (hd : 0 < d) (s : (space K).Raw)
    (hs : (hyperplane K ^ d).Reg s) (hn : s ≠ 0) :
    let Z := {x : space K | ¬ IsUnit (s x)}
    IsClosed Z ∧ Z.Nonempty ∧ Z ≠ Set.univ ∧
      ∃ x : space K, Order.height x = 1 ∧ x ∈ Z := by
  classical
  have := integral K
  have := (rank_two (base K) (surface K)).smooth
  have := IsProjective.isProper (base K)
  let Z : Set (space K) := {x | ¬ IsUnit (s x)}
  have hclosed : IsClosed Z := by
    have he : Z = ((space K).unitOpen s : Set (space K))ᶜ := by
      ext x
      exact (not_congr (hs.mem_unitOpen (x := x))).symm
    rw [he]
    exact ((space K).unitOpen s).isOpen.isClosed_compl
  have hproper : Z ≠ Set.univ := by
    intro he
    have hh : ¬ IsUnit (s (genericPoint (space K))) := he.ge (Set.mem_univ _)
    exact hh (gen_unit_of_ne hs hn)
  have hne : Z.Nonempty := by
    by_contra! hem
    have hu (x : space K) : IsUnit (s x) := by
      by_contra hx
      have : x ∈ Z := hx
      rw [hem] at this
      exact this
    obtain ⟨l,_⟩ := exists_line_avoiding (genericPoint (space K))
    have := Line.integral_source K
    have := l.closed_immersion
    have := IsProjective.of_isClosedImmersion l.incl
    have := IsProjective.comp l.incl (base K)
    let t := l.incl.rawMap s
    have ht : ((l.incl.lineMap (hyperplane K))^d).Reg t := by
      simpa only [map_pow] using hs.pull l.incl
    have htunit (x : source K) : IsUnit (t x) :=
      (l.incl.isUnit_rawMap s x).mpr (hu _)
    have ht0 : t ≠ 0 := by
      intro he
      exact (htunit (genericPoint _)).ne_zero (congrFun he _)
    have he := degree_eq_zeros (l.incl ≫ base K) (Line.source_dim K) ht ht0
    have hz : zeros t = 0 := by
      change (∑ᶠ x : source K, (vanishing t x).toNat) = 0
      exact (finsum_congr (fun x => by rw [(vanishing_eq_zero x).mpr (htunit x)])).trans
        (by simp)
    rw [hz, Numeric.power_degree (l.incl ≫ base K) (Line.source_dim K), l.degree_one] at he
    omega
  obtain ⟨x,hx⟩ := hne
  have := (base K).isRegularLocalRing x
  have := (base K).isDomain_os x
  have := IsRegularLocalRing.uniqueFactorizationMonoid ((space K).Os x)
  have := IsRegularLocalRing.uniqueFactorizationMonoid ((space K).Os x)
  have hgen : (space K).atGen s ≠ 0 := (gen_unit_of_ne hs hn).ne_zero
  obtain ⟨y,_,hy,hys⟩ := divisor_through hs hgen x hx
  let _ := hy
  exact ⟨hclosed, ⟨x,hx⟩, hproper, y, height_dvr (base K) (surface K) y, hys⟩

end DML.ProjectivePlane
