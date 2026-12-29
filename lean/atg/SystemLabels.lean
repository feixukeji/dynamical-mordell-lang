import BoundaryLabels
import ExceptionalChange
import FrameTransport

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Extension

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
noncomputable def boundaryLabelEquiv {K F : Type} [Field K] [Field F]
    [IsAlgClosed K] [IsAlgClosed F] [CharZero K] [CharZero F]
    (b : Sp F ⟶ Sp K) {f : space K ⟶ space K} {g : space F ⟶ space F}
    [IsFinite f] [IsDominant f] [IsFinite g] [IsDominant g]
    (hf : f ≫ base K = base K) (hg : g ≫ base F = base F)
    (he : g ≫ dropPlane b = dropPlane b ≫ f) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (m : Line F)
    (_hl : (⇑f) ⁻¹' l.carrier = l.carrier) (_hm : (⇑g) ⁻¹' m.carrier = m.carrier)
    (hlm : (⇑(dropPlane b)) ⁻¹' l.carrier = m.carrier) :
    BoundaryLabel g m ≃ BoundaryLabel f l := by
  classical
  have := integral K
  have := integral F
  have := (rank_two (base K) (surface K)).smooth
  have : IsProjective (base K) := inferInstance
  let j := dropPlane b
  have sq : IsPullback j (base F) (base K) b := plane_square b
  have := Line.integral_source K
  have := l.closed_immersion
  have hy : Order.height (l.incl (genericPoint (source K))) = 1 := by
    rw [l.incl.height_of_isClosedImmersion]
    have hh := Scheme.dim_eq_height (x := genericPoint (source K))
      (fun w => genericPoint_specializes w)
    exact WithBot.coe_eq_coe.mp (hh.symm.trans (Line.source_dim K))
  let down (p : BoundaryLabel g m) : BoundaryLabel f l :=
    ⟨j p.val, hlm.ge p.property.1,
      exceptional_down (base K) (base F) j b sq f hf g hg he (surface K)
        (ample K) hd hp _ hy p.property.2⟩
  have jin {x y : space F} (hx : IsClosed {j x}) (hxy : j x = j y) : x = y := by
    have hx' : x ∈ (⇑j) ⁻¹' {j x} := rfl
    have hy' : y ∈ (⇑j) ⁻¹' {j x} := hxy.symm
    rw [fiber_eq_singleton (base K) (base F) j b sq _ hx] at hx' hy'
    exact (mem_singleton_iff.mp hx').trans (mem_singleton_iff.mp hy').symm
  have sur (p : BoundaryLabel f l) : ∃ q : BoundaryLabel g m, down q = p := by
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback sq p.val
      (Classical.ofNonempty : Sp F) (Subsingleton.elim _ _)
    have hzm : z ∈ m.carrier := hlm.le (show j z ∈ l.carrier from hz.symm ▸ p.property.1)
    have hze : z ∈ exceptionalPoints g := exceptional_up (base K) (base F) j b sq f g he
      (hz.symm ▸ p.property.2)
    exact ⟨⟨z,hzm,hze⟩,Subtype.ext hz⟩
  exact Equiv.ofBijective down ⟨fun x y h => Subtype.ext
    (jin (down x).property.2.1 (congrArg Subtype.val h)),sur⟩

theorem boundaryLabelEquiv_step {K F : Type} [Field K] [Field F]
    [IsAlgClosed K] [IsAlgClosed F] [CharZero K] [CharZero F]
    (b : Sp F ⟶ Sp K) {f : space K ⟶ space K} {g : space F ⟶ space F}
    [IsFinite f] [IsDominant f] [IsFinite g] [IsDominant g]
    (hf : f ≫ base K = base K) (hg : g ≫ base F = base F)
    (he : g ≫ dropPlane b = dropPlane b ≫ f) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (m : Line F)
    (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (hm : (⇑g) ⁻¹' m.carrier = m.carrier)
    (hlm : (⇑(dropPlane b)) ⁻¹' l.carrier = m.carrier) (p : BoundaryLabel g m) :
    boundaryLabelEquiv b hf hg he hd hp l m hl hm hlm (labelStep hm p) =
      labelStep hl (boundaryLabelEquiv b hf hg he hd hp l m hl hm hlm p) := by
  apply Subtype.ext
  exact congrArg (fun h : space F ⟶ space K => h p.val) he

def systemStep {K : Type} [Field K] {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    {l : Line K} (hl : (⇑f) ⁻¹' l.carrier = l.carrier) (d : ℕ)
    (a b u : BoundaryLabel f l → K) (x : K × BoundaryLabel f l) :
    K × BoundaryLabel f l := ((a x.2 * x.1 + b x.2)^d / u x.2, labelStep hl x.2)

theorem systemStep_semiconj {K F : Type} [Field K] [Field F]
    {f : space K ⟶ space K} {g : space F ⟶ space F}
    [IsFinite f] [IsDominant f] [IsFinite g] [IsDominant g]
    {l : Line K} {m : Line F} (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
    (hm : (⇑g) ⁻¹' m.carrier = m.carrier) (φ : K →+* F)
    (e : BoundaryLabel g m ≃ BoundaryLabel f l)
    (he : ∀ p, e (labelStep hm p) = labelStep hl (e p)) (d : ℕ)
    (a b u : BoundaryLabel f l → K) (A B U : BoundaryLabel g m → F)
    (ha : ∀ p, A p = φ (a (e p))) (hb : ∀ p, B p = φ (b (e p)))
    (hu : ∀ p, U p = φ (u (e p))) :
    Semiconj (fun x : K × BoundaryLabel f l => (φ x.1, e.symm x.2))
      (systemStep hl d a b u) (systemStep hm d A B U) := by
  rintro ⟨x,p⟩
  have hh : e.symm (labelStep hl p) = labelStep hm (e.symm p) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  simp [systemStep, ha, hb, hu, hh, map_div₀, map_pow, map_add, map_mul]

end DML.ProjectivePlane
