module

public import LocalColength

/-! The local degree is the length of the scheme-theoretic fibre at the
chosen point. Any other point of that fibre consumes at least one unit
of the global degree. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped ENat
variable {X Y : Scheme.{0}} {K : Type} [Field K]

def localLength (f : X ⟶ Y) (x : X) : ℕ∞ :=
  Module.length (X.Os x) (X.Os x ⧸ (maximalIdeal (Y.Os (f x))).map (f.mapOs x))

theorem localLength_pos (f : X ⟶ Y) (x : X) : 0 < localLength f x := by
  rw [localLength,Module.length_pos_iff,Ideal.Quotient.nontrivial_iff]
  exact (map_maximalIdeal_lt_top (f.mapOs x)).ne

theorem length_etale {f : X ⟶ Y} {x : X} (h : f.EtaleAt x) :
    localLength f x = 1 := by
  rw [localLength,h.map_maximalIdeal,Module.length_eq_one_iff]
  exact isSimpleModule_iff_isCoatom.mpr Ideal.IsMaximal.out

theorem length_at_point (i : Sp K ⟶ Y) [IsClosedImmersion i] (k : Sp K) :
    i.ker.stalk (i k) = maximalIdeal (Y.Os (i k)) := by
  rw [Subsingleton.elim k (genericPoint (Sp K)),i.stalk_ker]
  let _ := (Sp K).fieldGeneric
  let g := i.mapOs (genericPoint (Sp K))
  apply le_antisymm (le_maximalIdeal (RingHom.ker_ne_top g))
  intro a ha
  exact of_not_not fun hn => mem_nonunits_iff.mp ha
    (IsUnit.of_map g a (isUnit_iff_ne_zero.mpr hn))

theorem fibre_length (f : X ⟶ Y) (i : Sp K ⟶ Y) [IsClosedImmersion i]
    (z : (pullback f i : Scheme)) :
    localLength f (pullback.fst f i z) =
      Module.length ((pullback f i).Os z) ((pullback f i).Os z) := by
  let j := pullback.fst f i
  rw [← j.colength_ker,Scheme.IdealSheafData.ker_of_closed_pullback
    (IsPullback.of_hasPullback f i),Scheme.IdealSheafData.colength,
    Scheme.IdealSheafData.stalk_comap]
  have eq : f (j z) = i (pullback.snd f i z) := by
    rw [← Scheme.Hom.comp_apply,pullback.condition,Scheme.Hom.comp_apply]
  have hk : i.ker.stalk (f (j z)) = maximalIdeal (Y.Os (f (j z))) := by
    rw [eq,length_at_point]
  rw [hk]; rfl

variable [IsAlgClosed K] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : Y ⟶ Sp K) [IsProjective π] (f : X ⟶ Y) [IsFinite f] [Flat f] [IsDominant f]
include π

theorem length_degree (x : X) (hx : IsClosed {f x}) :
    localLength f x ≤ coverDegree f ∧
      ∀ y : X, f y = f x → y ≠ x → localLength f x + 1 ≤ coverDegree f := by
  classical
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let i := pointOfClosedPoint π (f x) hx
  have : IsClosedImmersion (i ≫ π) := by rw [pointOfClosedPoint_comp]; infer_instance
  have : IsClosedImmersion i := .of_comp _ π
  let k : Sp K := IsLocalRing.closedPoint K
  let j := pullback.fst f i
  let g := pullback.snd f i
  have he : i k = f x := pointOfClosedPoint_apply ..
  have := g.finite_of_isFinite_field
  let _ := Fintype.ofFinite (pullback f i : Scheme)
  have eq : (coverDegree f : ℕ∞) =
      ∑ z : (pullback f i : Scheme), localLength f (j z) := by
    rw [← rank_eq_degree f (i k),← Scheme.Hom.finrank_pullback_snd f i k,g.finrank_field]
    exact Finset.sum_congr rfl fun z _ => (fibre_length f i z).symm
  obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback x k he.symm
  rw [eq]
  constructor
  · exact (show localLength f x = localLength f (j z) by rw [hz]).trans_le
      (Finset.single_le_sum (f := fun a => localLength f (j a)) (fun a _ => (localLength_pos f _).le) (Finset.mem_univ z))
  intro y hy hn
  obtain ⟨w,hw,_⟩ := Scheme.Pullback.exists_preimage_pullback y k (hy.trans he.symm)
  have hne : z ≠ w := fun e => hn (hw.symm.trans ((congrArg j e.symm).trans hz))
  have hh : localLength f (j z) + localLength f (j w) ≤
      ∑ a, localLength f (j a) := by
    rw [← Finset.sum_pair hne (f := fun a => localLength f (j a))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => zero_le)
  rw [hz,hw] at hh
  exact (add_le_add le_rfl (Order.one_le_iff_pos.mpr (localLength_pos f y))).trans hh

end DML.Ramification
