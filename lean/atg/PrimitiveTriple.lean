module

public import CommonPlaneFinite
public import CenteredAxes
public import PowerSupport
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace MvPolynomial IsLocalRing
open DML.Eigen OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

private theorem affine_family_finite {K ι : Type} [Field K] (P : ι → Poly K)
    (hn : ∃ i, P i ≠ 0) (hp : ∀ r : Poly K, (∀ i, r ∣ P i) → IsUnit r) :
    {v : Fin 2 → K | ∀ i, MvPolynomial.eval v (P i) = 0}.Finite := by
  classical
  obtain ⟨i,hi⟩ := hn
  obtain ⟨s,hs,ha⟩ := UniqueFactorizationMonoid.exists_prime_factors (P i) hi
  have he (r : ↥{r : Poly K | r ∈ s}) : ∃ j, ¬ (r : Poly K) ∣ P j := by
    by_contra! hh
    exact (hs _ r.property).not_isUnit (hp _ hh)
  choose j hj using he
  have hf (r : ↥{r : Poly K | r ∈ s}) :
      {v : Fin 2 → K | eval v (r : Poly K) = 0 ∧ eval v (P (j r)) = 0}.Finite := by
    have hr := hs _ r.property
    have hq : P (j r) ≠ 0 := fun h => hj r (by rw [h]; exact dvd_zero _)
    exact affine_common_finite _ _ hr.ne_zero hq
      (hr.irreducible.isRelPrime_iff_not_dvd.mpr (hj r))
  have : Finite ↥{r : Poly K | r ∈ s} := Set.finite_coe_iff.mpr s.finite_toSet
  apply (Set.finite_iUnion hf).subset
  intro v hv
  have hv' : MvPolynomial.eval v s.prod = 0 :=
    ((ha.map (MvPolynomial.eval v)).eq_zero_iff).mpr (hv i)
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hv'
  obtain ⟨r,hr,hr'⟩ := Multiset.mem_map.mp hv'
  exact Set.mem_iUnion.mpr ⟨⟨r,hr⟩,hr',hv (j ⟨r,hr⟩)⟩


private def axesAt (K : Type) [Field K] (i : Fin 3) : Axes K :=
  ⟨i, i.succAboveOrderIso.toEquiv.trans
    (Equiv.subtypeEquivRight (by intro j; simp)), 0⟩

private theorem restrict_family_primitive {K ι : Type} [Field K] (u : Axes K)
    (P : ι → Form K) (n : ℕ) (hh : ∀ i, (P i).IsHomogeneous n)
    (hp : ∀ r : Form K, (∀ i, r ∣ P i) → IsUnit r) (hn : ∃ i, P i ≠ 0) :
    (∃ i, u.restrict (P i) ≠ 0) ∧
      (∀ r : Poly K, (∀ i, r ∣ u.restrict (P i)) → IsUnit r) := by
  have hn' : ∃ i, u.restrict (P i) ≠ 0 := by
    obtain ⟨i,hi⟩ := hn
    refine ⟨i,fun he => hi ?_⟩
    apply u.restrict_injective_homogeneous (hh i) (isHomogeneous_zero _ _ _)
    simpa using he
  refine ⟨hn',fun r hr => ?_⟩
  have hu : IsUnit (u.homogenize r r.totalDegree) := hp _ (fun i => by
    by_cases hi : P i = 0
    · rw [hi]
      exact dvd_zero _
    exact u.homogenize_dvd_of_restrict_dvd (hh i) hi (hr i))
  have hu' : IsUnit (u.restrict (u.homogenize r r.totalDegree)) := hu.map u.restrict.toRingHom
  rwa [u.restrict_homogenize] at hu'

private noncomputable def pointVec {K : Type} [Field K] [IsAlgClosed K]
    (z : space K) (hz : IsClosed {z}) : Fin 3 → K :=
  fun i => (closedRelativePoint z hz).val.eval (PSpace.relX (Sp K) i)

private theorem pointVec_rep {K : Type} [Field K] [IsAlgClosed K]
    (z : space K) (hz : IsClosed {z}) :
    PSpace.Rep (PSpace.relPt (closedRelativePoint z hz)) (pointVec z hz) :=
  (PSpace.hasCoords_relX (Sp K)).rep (closedRelativePoint z hz).val

private theorem pointVec_zero {K : Type} [Field K] [IsAlgClosed K]
    {z : space K} (hz : IsClosed {z}) {P : Form K}
    (h : ¬ IsUnit (PSpace.poly P z)) :
    ((MvPolynomial.eval (pointVec z hz)) P) = 0 := by
  have hx : (closedRelativePoint z hz).val.hom ≫ base K = 𝟙 _ :=
    congrArg Scheme.pt.hom (closedRelativePoint z hz).property
  have he : (Scheme.Hom.pt (base K) (closedRelativePoint z hz).val).toRingHom =
      RingHom.id K := by
    have hpt : (base K).pt (closedRelativePoint z hz).val = Sp.pt (RingHom.id K) :=
      Scheme.pt.ext (hx.trans Sp.map_id.symm)
    rw [hpt, Sp.toRingHom_pt]
  have hh := (Scheme.pt.eval_eq_zero_iff (closedRelativePoint z hz).val
    (PSpace.poly P)).mpr
    (mem_nonunits_iff.mpr (by rw [closedRelativePoint_support]; exact h))
  have he' := PSpace.eval_poly (closedRelativePoint z hz).val P
  change (closedRelativePoint z hz).val.eval (PSpace.poly P) = _ at he'
  rw [he'] at hh
  change (MvPolynomial.eval₂Hom ((Scheme.Hom.pt (base K) (closedRelativePoint z hz).val).toRingHom)
    (pointVec z hz)) P = 0 at hh
  rw [he] at hh
  exact hh

private theorem pointVec_ne {K : Type} [Field K] [IsAlgClosed K]
    {z : space K} (hz : IsClosed {z}) {i : Fin 3}
    (hi : z ∈ PSpace.relChart (Sp K) i) : pointVec z hz i ≠ 0 := by
  have hu := (PSpace.isUnit_relX (Sp K) i z).mpr hi
  rw [← closedRelativePoint_support z hz] at hu
  have hh := ((Scheme.pt.eval_eq_zero_iff (closedRelativePoint z hz).val
    (PSpace.relX (Sp K) i)).mp)
  intro he
  exact (mem_nonunits_iff.mp (hh he)) hu

private noncomputable def chartVec {K : Type} [Field K] [IsAlgClosed K]
    (i : Fin 3) (z : space K) (hz : IsClosed {z}) : Fin 2 → K :=
  fun j => pointVec z hz ((axesAt K i).idx j) / pointVec z hz i

private theorem chartVec_zero {K : Type} [Field K] [IsAlgClosed K]
    {z : space K} (hz : IsClosed {z}) (i : Fin 3)
    (hi : z ∈ PSpace.relChart (Sp K) i) {n : ℕ} {P : Form K}
    (hp : P.IsHomogeneous n) (h : ¬ IsUnit (PSpace.poly P z)) :
    MvPolynomial.eval (chartVec i z hz) ((axesAt K i).restrict P) = 0 := by
  let u := axesAt K i
  let f : Form K →+* K := MvPolynomial.eval (pointVec z hz)
  let g : Poly K →+* K := MvPolynomial.eval (chartVec i z hz)
  have hc (c : K) : f (C c) = g (C c) := by simp [f,g]
  have hn : f (X u.i) ≠ 0 := by simpa [f,u,axesAt] using pointVec_ne hz hi
  have he (j : Fin 2) : g (X j) = f (X (u.idx j)) / f (X u.i) - g (C (u.c j)) := by
    simp [f,g,chartVec,u,axesAt]
  have hh := u.scale hp f g hc hn he
  have hz' : f P = 0 := pointVec_zero hz h
  rw [hz'] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hn)

private theorem chartVec_inj {K : Type} [Field K] [IsAlgClosed K]
    (i : Fin 3) {z z' : space K} (hz : IsClosed {z}) (hz' : IsClosed {z'})
    (hi : z ∈ PSpace.relChart (Sp K) i) (hi' : z' ∈ PSpace.relChart (Sp K) i)
    (he : chartVec i z hz = chartVec i z' hz') : z = z' := by
  have hn := pointVec_ne hz hi
  have hn' := pointVec_ne hz' hi'
  let u := axesAt K i
  have hratio (k : Fin 3) :
      pointVec z hz k / pointVec z hz i = pointVec z' hz' k / pointVec z' hz' i := by
    rcases u.cases k with hk|⟨j,hk⟩
    · change k = i at hk
      subst k
      rw [div_self hn, div_self hn']
    · subst k
      exact congrFun he j
  have hcross (k l : Fin 3) :
      pointVec z hz k * pointVec z' hz' l = pointVec z hz l * pointVec z' hz' k := by
    have h1 := (div_eq_div_iff hn hn').mp (hratio k)
    have h2 := (div_eq_div_iff hn hn').mp (hratio l)
    apply (mul_right_cancel₀ hn')
    calc
      _ = (pointVec z hz k * pointVec z' hz' i) * pointVec z' hz' l := by ring
      _ = _ := by rw [h1]; linear_combination - (pointVec z' hz' k) * h2
  have hh : closedRelativePoint z hz = closedRelativePoint z' hz' :=
    PSpace.relPt_injective ((pointVec_rep z hz).eq_iff_cross (pointVec_rep z' hz') |>.mpr hcross)
  exact (closedRelativePoint_support z hz).symm.trans
    ((congrArg (fun x : (PSpace.rel (Fin 3) (Sp K)).pt (⟨𝟙 _⟩ : (Sp K).pt K) =>
      x.val.support) hh).trans (closedRelativePoint_support z' hz'))

private theorem chart_family_finite {K ι : Type} [Field K] [IsAlgClosed K]
    (X : ι → Form K) (n : ℕ) (hh : ∀ j, (X j).IsHomogeneous n)
    (hp : ∀ r : Form K, (∀ j, r ∣ X j) → IsUnit r) (hn : ∃ j, X j ≠ 0) (i : Fin 3) :
    {z : space K | IsClosed {z} ∧ z ∈ PSpace.relChart (Sp K) i ∧ ∀ j, z ∈ zeroSet (X j)}.Finite := by
  classical
  let u := axesAt K i
  obtain ⟨hn',hp'⟩ := restrict_family_primitive u X n hh hp hn
  have hf := affine_family_finite (fun j => u.restrict (X j)) hn' hp'
  let T := {z : space K | IsClosed {z} ∧ z ∈ PSpace.relChart (Sp K) i ∧ ∀ j, z ∈ zeroSet (X j)}
  let f : T → (Fin 2 → K) := fun z => chartVec i z.val z.property.1
  have hinj : Function.Injective f := by
    intro z z' he
    exact Subtype.ext (chartVec_inj i z.property.1 z'.property.1 z.property.2.1 z'.property.2.1 he)
  have : Finite {v : Fin 2 → K | ∀ j, eval v (u.restrict (X j)) = 0} :=
    Set.finite_coe_iff.mpr hf
  have hm (z : T) (j : ι) : eval (f z) (u.restrict (X j)) = 0 :=
    chartVec_zero z.property.1 i z.property.2.1 (hh j) (z.property.2.2 j)
  have : Finite T := Finite.of_injective
    (fun z : T => (⟨f z,hm z⟩ : {v : Fin 2 → K | ∀ j, eval v (u.restrict (X j)) = 0}))
    (fun _ _ he => hinj (congrArg Subtype.val he))
  exact Set.toFinite T

theorem primitive_common_finite {K ι : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (X : ι → Form K) (n : ℕ) (hh : ∀ j, (X j).IsHomogeneous n)
    (hX : ∃ j, X j ≠ 0) (primitive : ∀ r : Form K, (∀ j, r ∣ X j) → IsUnit r) :
    {z : space K | ∀ j, z ∈ zeroSet (X j)}.Finite := by
  classical
  have := IsProjective.isProper (base K)
  have := LocallyOfFiniteType.jacobsonSpace (base K)
  let Z := {z : space K | ∀ j, z ∈ zeroSet (X j)}
  have hZ : IsClosed Z := by
    have he : Z = ⋂ j, zeroSet (X j) := by ext z; simp [Z]
    rw [he]
    apply isClosed_iInter
    intro j
    have hr := PSpace.reg_poly (hh j)
    have he : zeroSet (X j) = ((space K).unitOpen (PSpace.poly (X j)) : Set _)ᶜ := by
      ext z
      exact (not_congr hr.mem_unitOpen).symm
    rw [he]
    exact ((space K).unitOpen _).isOpen.isClosed_compl
  have hf : (Z ∩ closedPoints (space K)).Finite := by
    apply (Set.finite_iUnion (fun i : Fin 3 =>
      chart_family_finite X n hh primitive hX i)).subset
    intro z hz
    obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart (Sp K) z
    exact Set.mem_iUnion.mpr ⟨i,hz.2,hi,hz.1⟩
  have hc : IsClosed (Z ∩ closedPoints (space K)) := by
    have he : Z ∩ closedPoints (space K) =
        ⋃ z ∈ Z ∩ closedPoints (space K), ({z} : Set (space K)) := by ext z; simp
    rw [he]
    exact hf.isClosed_biUnion fun z hz => hz.2
  have he := JacobsonSpace.closure_inter_closedPoints_eq_closure hZ.isLocallyClosed
  rw [hc.closure_eq,hZ.closure_eq] at he
  change Z.Finite
  rw [← he]
  exact hf

theorem primitive_triple_finite {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (X : Fin 3 → Form K) (n : ℕ) (hh : ∀ j, (X j).IsHomogeneous n)
    (hX : X ≠ 0) (primitive : ∀ r : Form K, (∀ j, r ∣ X j) → IsUnit r) :
    {z : space K | ∀ j, z ∈ zeroSet (X j)}.Finite := by
  apply primitive_common_finite X n hh _ primitive
  by_contra! h
  exact hX (funext h)

end DML.ProjectivePlane
