import ContractionPicard
import ContractionMargin
import CurveMapCanonical
import FixedStalk

noncomputable section
namespace DML.Picard
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification
open scoped nonZeroDivisors

private theorem section_local_ratio {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (z : X) {a b : X.Os z} (hb : b ≠ 0) (h : Associated b a) :
    LocalUnit z (X.toFn z a / X.toFn z b) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u, ?_⟩
  rw [← hu, map_mul]
  exact (mul_div_cancel_left₀ _ ((map_ne_zero_iff _ (X.toFn_injective z)).mpr hb)).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem fixed_prime_power {K : Type} [Field K] {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (π : X ⟶ Sp K) [IsProjective π] [Smooth π]
    (dim : topologicalKrullDim X = 2) (f : X ⟶ X) [IsFinite f] [IsDominant f]
    {x : X} (hx : Order.height x = 1) (hfix : f x = x)
    (hpre : (⇑f) ⁻¹' {x} = {x}) :
    ∃ n : ℕ, 0 < n ∧ (f.lineMap (primeLine x)).Isomorphic ((primeLine x)^n) := by
  classical
  have := IsProjective.isProper π
  have : LocallyOfFiniteType π := inferInstance
  have := dvr_prime (rank_two π dim) x hx
  let t := primeEquation x
  let φ := fixedStalk f hfix
  have ht : Irreducible (t x) := prime_parameter π dim hx
  have hne : φ (t x) ≠ 0 := by
    intro he
    have hi : Function.Injective φ := by
      have aux (y : X) (hy : f x = y) : Function.Injective (f.mapOs' x y hy) := by
        subst y
        exact f.injective_mapOs_of_dominant x
      exact aux x hfix
    exact ht.ne_zero (hi (by simpa using he))
  obtain ⟨n,hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hne ht
  have hn0 : 0 < n := by
    by_contra! hn'
    have he : n = 0 := by omega
    have hh : IsUnit (φ (t x)) := by
      rw [he, pow_zero] at hn
      exact associated_one_iff_isUnit.mp hn
    exact ht.not_isUnit (IsUnit.of_map φ _ hh)
  let a := f.mapFn (X.atGen t) / (X.atGen t)^n
  have ht0 : X.atGen t ≠ 0 := prime_equation_ne (rank_two π dim) hx _
  have ha : a ≠ 0 := div_ne_zero ((map_ne_zero f.mapFn).mpr ht0) (pow_ne_zero _ ht0)
  have hr : (primeLine x).Reg t := (cuts_cartier (prime_cartier (rank_two π dim) x hx)).reg
  have hrat (w : X) :
      ((f.lineMap (primeLine x)) / (primeLine x)^n).coeff w * a =
        f.mapFn (X.toFn (f w) (t (f w))) / (X.toFn w (t w))^n := by
    dsimp [a]
    rw [coeff_div, coeff_pow, DML.Picard.map_line_coeff, div_mul_div_comm, ← mul_pow,
      ← (hr w).toFn, ← map_mul, ← (hr (f w)).toFn]
  have hgood (w : X) (hw : Order.height w = 1) :
      LocalUnit w (((f.lineMap (primeLine x)) / (primeLine x)^n).coeff w * a) := by
    rw [hrat]
    by_cases he : w = x
    · subst w
      have hmap : f.mapFn (X.toFn x (t x)) = X.toFn x (φ (t x)) := by
        have aux (y : X) (hy : f x = y) :
            f.mapFn (X.toFn y (t y)) = X.toFn x (f.mapOs' x y hy (t y)) := by
          subst y
          exact f.mapFn_toFn x _
        exact aux x hfix
      have heq : f.mapFn (X.toFn (f x) (t (f x))) = X.toFn x (φ (t x)) := by
        have aux (y : X) (hy : f x = y) :
            f.mapFn (X.toFn (f x) (t (f x))) = X.toFn x (f.mapOs' x y hy (t y)) := by
          subst y
          exact f.mapFn_toFn x _
        exact aux x hfix
      rw [heq, ← map_pow]
      exact section_local_ratio x (pow_ne_zero _ ht.ne_zero) hn.symm
    have hfw : f w ≠ x := fun h => he (hpre.le (show w ∈ (⇑f) ⁻¹' {x} from h))
    have hfw' := (height_image π f w).trans hw
    have hu : IsUnit (t (f w)) := (prime_equation_unit (rank_two π dim) hx _).mpr
      (fun hh => hfw (prime_eq_of_mem hx hfw' hh))
    have hv : IsUnit (t w) := (prime_equation_unit (rank_two π dim) hx _).mpr
      (fun hh => he (prime_eq_of_mem hx hw hh))
    rw [f.mapFn_toFn, ← map_pow]
    exact (LocalUnit.of_unit (hu.map (f.mapOs w))).mul
      (LocalUnit.of_unit (hv.pow n)).inv
  refine ⟨n,hn0,?_⟩
  exact (frame_iso π dim (L := (primeLine x)^n)
    (M := f.lineMap (primeLine x)) (a := a) ha hgood).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
theorem negative_section_degree {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X B : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral B]
    (π : X ⟶ Sp K) (ρ : B ⟶ Sp K) [IsProjective π] [Smooth π]
    [IsProjective ρ] (hb : SmoothN ρ 1) (dim : topologicalKrullDim X = 2)
    (p : X ⟶ B) [IsSeparated p] (s : B ⟶ X) (hs : s ≫ p = 𝟙 B)
    (hp : p ≫ ρ = π) (f : X ⟶ X) [IsFinite f] [IsDominant f]
    (g : B ⟶ B) [IsFinite g] [IsDominant g]
    (hfg : f ≫ p = p ≫ g) (hg : g ≫ ρ = ρ)
    (hpre : (⇑f) ⁻¹' {s (genericPoint B)} = {s (genericPoint B)})
    (hneg : weight (primeLine (s (genericPoint B))) (s (genericPoint B)) < 0) :
    ∃ n : ℕ, 0 < n ∧ s ≫ f = g ≫ s ∧
      (f.lineMap (primeLine (s (genericPoint B)))).Isomorphic
        ((primeLine (s (genericPoint B)))^n) ∧ coverDegree g = n := by
  classical
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  have : IsClosedImmersion (s ≫ p) := by rw [hs]; infer_instance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s p
  let x := s (genericPoint B)
  have hx : Order.height x = 1 := by
    rw [show x = s (genericPoint B) from rfl, s.height_of_isClosedImmersion]
    exact WithBot.coe_eq_coe.mp
      ((Scheme.dim_eq_height (x := genericPoint B) (fun w => genericPoint_specializes w)).symm.trans
        (dim_curve hb))
  have hsur : Function.Surjective f := range_eq_univ.mp
    (f.isClosedMap.isClosed_range.closure_eq.symm.trans f.denseRange.closure_range)
  have hfix : f x = x := by
    obtain ⟨y,hy⟩ := hsur x
    have : y = x := hpre.le (show y ∈ (⇑f) ⁻¹' {x} from hy)
    simpa [this] using hy
  have hr : range (⇑s) = closure {x} := by
    have hh := (genericPoint_spec B).image s.continuous
    rw [image_univ, s.isClosedMap.isClosed_range.closure_eq] at hh
    exact hh.symm
  have hsub : range (⇑(s ≫ f)) ⊆ range (⇑s) := by
    rw [hr]
    rintro _ ⟨y,rfl⟩
    rw [Scheme.Hom.comp_apply]
    have he : x ⤳ s y := specializes_iff_mem_closure.mpr (hr.le (mem_range_self _))
    have hh := he.map f.continuous
    rw [hfix] at hh
    exact specializes_iff_mem_closure.mp hh
  obtain ⟨v,hv⟩ := IsClosedImmersion.exists_lift_of_reduced (s ≫ f) s hsub
  have hv' : v = g := by
    calc
      v = (v ≫ s) ≫ p := by rw [Category.assoc, hs, Category.comp_id]
      _ = (s ≫ f) ≫ p := by rw [hv]
      _ = g := by rw [Category.assoc, hfg, ← Category.assoc, hs, Category.id_comp]
  have hcomm : s ≫ f = g ≫ s := hv'.symm ▸ hv.symm
  obtain ⟨n,hn,hn'⟩ := fixed_prime_power π dim f hx hfix hpre
  have hneg' : degree (s.lineMap (primeLine x)) < 0 := by
    have := IsProjective.of_isClosedImmersion (incl x)
    have := IsProjective.comp (incl x) π
    have hrx : range (⇑s) = range (⇑(incl x)) := hr.trans (locus_range x).symm
    obtain ⟨u,hu,hu'⟩ := presentation_iso hrx
    have := hu
    have := IsProjective.of_isClosedImmersion s
    have hbase : s ≫ π = ρ := by
      rw [← hp, ← Category.assoc, hs, Category.id_comp]
    have hdg : coverDegree u = 1 := by
      rw [← rank_eq_degree u (genericPoint _), u.finrank_eq_one_of_isIso]
      rfl
    have : Flat u := inferInstance
    have : IsProjective (u ≫ incl x ≫ π) := by
      rw [← Category.assoc, hu', hbase]; infer_instance
    have he := flat_projection (incl x ≫ π) (locus_dim x hx)
      (u ≫ incl x ≫ π) (dim_curve hb) u rfl ((incl x).lineMap (primeLine x))
    rw [hdg, Nat.cast_one, one_mul, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
      hu'] at he
    exact he.trans_lt hneg
  have : Smooth ρ := hb.smooth
  have : Flat g := g.flat_of_smooth_lqf ρ ρ (fun z => by rw [hb.rdim, hb.rdim])
  have heq := flat_projection ρ (dim_curve hb) ρ (dim_curve hb) g hg (s.lineMap (primeLine x))
  have heq' : degree (g.lineMap (s.lineMap (primeLine x))) =
      (n:ℤ) * degree (s.lineMap (primeLine x)) := by
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, ← hcomm, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply,
      degree_congr ρ (dim_curve hb) (hn'.pull s), map_pow,
      Numeric.power_degree ρ (dim_curve hb)]
  have heq'' : coverDegree g = n := by
    have hh : (coverDegree g : ℤ) = n := by
      apply mul_right_cancel₀ (ne_of_lt hneg')
      exact heq.symm.trans heq'
    exact_mod_cast hh
  exact ⟨n,hn,hcomm,hn',heq''⟩

end DML.Picard
