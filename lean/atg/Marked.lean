module

public import Main
public import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import OAI.NumberTheory.Vojta.Noetherian
public import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Boundary
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SimpleCrossings

/-! Many distinct marked points suffice for the collision construction.
Use dimensions of spaces of sections, without a genus convention. -/
@[expose] public section
namespace DML.Marked
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}}
  (π : C ⟶ Sp k) [IsProjective π] [AlgebraicGeometry.IsIntegral C]
  (hdim : topologicalKrullDim C = 1)

include π hdim

/-- Restrict along a hyperplane. The increment of the dimension of sections
is at most the degree, even before Serre vanishing takes effect. -/
theorem increase {A : C.Line} (ha : A.IsVeryAmple π) (M : C.Line) :
    hd π (A * M) ≤ hd π M + degree A := by
  obtain ⟨s,hs,x,hx⟩ := ha.globallyGenerated.eff
  have hn : s ≠ 0 := fun h => hx.ne_zero (congrFun h x)
  obtain ⟨Z,j,hj,cut⟩ := exists_cut_of_ne hs hn
  have h := (cut.restriction π (A*M)).2.1
  rw [cut.hd_eq_zeros π hdim.le, mul_div_cancel_left, ← degree_eq_zeros π hdim hs hn] at h
  omega

theorem large_effective : ∃ c : ℤ, ∀ M : C.Line, c < degree M → Eff M := by
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  have jump (L : C.Line) : ∀ᶠ n : ℕ in atTop,
      hd π (A^n * L) - hd π (A^n) = degree L := by
    have he := (eventually_degree π hdim ha 1 L).filter_mono
      (show Filter.map (fun n : ℕ => (n : ℤ)) atTop ≤ atTop from tendsto_natCast_atTop_atTop)
    simpa only [eventually_map,zpow_natCast,mul_one] using he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (jump A)
  refine ⟨(N : ℤ)*degree A - hd π (A^N),fun M hm => ?_⟩
  have upper (n : ℕ) : hd π (A^n * M) ≤ hd π M + (n : ℤ)*degree A := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,Nat.cast_succ,add_mul,one_mul]
      have h := increase π hdim ha (A^n * M)
      omega
  have base (n : ℕ) (hn : N ≤ n) : hd π (A^n) =
      hd π (A^N) + (n : ℤ)*degree A - (N : ℤ)*degree A := by
    induction n,hn using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
      rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
      have h := hN n hn
      omega
  obtain ⟨n,he,hn⟩ := ((jump M).and (eventually_ge_atTop N)).exists
  rw [eff_iff_hd π]
  have := upper n
  have := base n hn
  omega

theorem many_points :
    ∃ N : ℕ, ∀ D : Set C, IsClosed D → D ≠ Set.univ →
      (boundaryIdeal D).IsCartier → N ≤ D.ncard → Big (logCanonical π D) := by
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have hA := (ha.isAmple).big
  obtain ⟨c,hc⟩ := large_effective π hdim
  let L := canonical π / A
  refine ⟨(c - degree L).toNat+1,fun D hD hn hcart hcard => ?_⟩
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
  apply (big_iff_exists_eff_div hA).mpr
  refine ⟨1,Nat.zero_lt_one,?_⟩
  rw [pow_one,logCanonical,mul_comm,mul_div_assoc]
  apply hc
  rw [degree_mul π hdim,degree_eq_zeros π hdim hcut.reg hne]
  unfold L at hcard
  omega

end DML.Marked

namespace DML.Marked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

open OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

/-- A bound depending on the fixed smooth curve, uniform in the positions
of the marked points. It suffices for a collision with a finite early set. -/
theorem geometric_marks {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π]
    [SmoothOfRelativeDimension 1 π] :
    ∃ N : ℕ, ∀ D : Set X, IsClosed D → D ≠ Set.univ →
      N ≤ D.ncard → GeomLogGeneral π D := by
  have : AlgebraicGeometry.IsIntegral (geom π) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback ..)
  have : SmoothOfRelativeDimension 1 (geomπ π) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback ..) inferInstance
  have hd : topologicalKrullDim (geom π) = 1 := by
    obtain ⟨_,h⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
      (inferInstance : SmoothOfRelativeDimension 1 (geomπ π))
    simpa using Pure.dim (show Pure (geomπ π) 1 from h)
  obtain ⟨N,hN⟩ := many_points (geomπ π) hd
  refine ⟨N,fun D hD hn hc => ?_⟩
  let B := (geomProj π) ⁻¹' D
  have hb : IsClosed B := hD.preimage (geomProj π).continuous
  have he : geomProj π '' B = D := Set.image_preimage_eq _ (geomProj π).surjective
  have hn' : B ≠ Set.univ := by
    intro h
    rw [h, Set.image_univ, (geomProj π).surjective.range_eq] at he
    exact hn he.symm
  have hf := (Lang.curve_finite (geomπ π) hb hn').1
  have hcard : N ≤ B.ncard := hc.trans (by
    calc
      D.ncard = (geomProj π '' B).ncard := congrArg Set.ncard he.symm
      _ ≤ B.ncard := Set.ncard_image_le hf)
  have hs := Lang.curve_snc (geomπ π) hb hn'
  refine ⟨geom π,𝟙 _,⟨inferInstance,?_,Birat.id _,?_⟩,?_⟩
  · rw [Category.id_comp]; infer_instance
  · rw [Category.id_comp]; exact hs
  · rw [Category.id_comp]
    exact hN _ hb hn' hs.isCartier hcard

/-- One can take the marks from any prescribed sequence of distinct
rational points. The threshold is chosen before the sequence. -/
theorem mark_visits {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProjective π] [GeometricallyIntegral π]
    [SmoothOfRelativeDimension 1 π] :
    ∃ N : ℕ, ∀ (s : ℕ → sectionsOf π) (z : Sp K),
      Function.Injective (fun n => (s n).val z) →
      let D := Set.range (fun i : Fin N => (s i.val).val z)
      IsClosed D ∧ D ≠ Set.univ ∧ GeomLogGeneral π D := by
  obtain ⟨N,hN⟩ := geometric_marks π
  refine ⟨N,fun s z hi => ?_⟩
  let u := fun i : Fin N => (s i.val).val z
  have hu : Function.Injective u := fun i j he => Fin.ext (hi he)
  have hc (n : ℕ) : IsClosed {(s n).val z} := by
    have := IsProjective.isProper π
    have : IsClosedImmersion ((s n).val ≫ π) := by rw [(s n).property]; infer_instance
    have := IsClosedImmersion.of_comp (s n).val π
    have he : Set.range (s n).val = {(s n).val z} := by
      ext x
      exact ⟨by rintro ⟨y,rfl⟩; rw [Subsingleton.elim y z]; exact rfl,
        fun h => ⟨z,(Set.mem_singleton_iff.mp h).symm⟩⟩
    rw [← he]
    exact (s n).val.isClosedEmbedding.isClosed_range
  have hD : IsClosed (Set.range u) := by
    rw [Set.range_eq_iUnion]
    exact isClosed_iUnion_of_finite fun i => hc i.val
  have hne : Set.range u ≠ Set.univ := by
    intro he
    obtain ⟨i,h⟩ := he.ge (Set.mem_univ ((s N).val z))
    exact i.isLt.ne (hi h)
  refine ⟨hD,hne,hN _ hD hne ?_⟩
  rw [Set.ncard_range_of_injective hu,Nat.card_fin]

end DML.Marked
