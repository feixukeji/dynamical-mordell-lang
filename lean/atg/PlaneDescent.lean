module

public import PlaneCoordinates
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! Descent for a birational polynomial self-map of the plane.
Keep the numerator and denominator witnesses in the field of definition.
For nonclosed points use their full residue fields before descent. -/
@[expose] public noncomputable section
namespace DML.Plane
open MvPolynomial Set Function

abbrev Poly (K : Type) [Field K] := MvPolynomial (Fin 2) K
variable {K L : Type} [Field K] [Field L]

def Zeros (P : Fin 2 → Poly K) (x : Fin 2 → K) (H : Set (Poly K)) : Prop :=
  PeriodicTail (fun n => ∀ h ∈ H, eval x ((⇑(aeval P))^[n] h) = 0)

def FiniteBase : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG →
    ∀ (P : Fin 2 → Poly K), CoordinateInverse (aeval P) →
      ∀ x H, Zeros P x H

theorem comap_mem (σ : Poly K →ₐ[K] Poly K) (x : PrimeSpectrum (Poly K))
    (n : ℕ) (h : Poly K) :
    h ∈ ((PrimeSpectrum.comap σ.toRingHom)^[n] x).asIdeal ↔ (⇑σ)^[n] h ∈ x.asIdeal := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply σ]
    exact ih _

theorem subst_map (φ : K →+* L) (P : Fin 2 → Poly K) (h : Poly K) :
    MvPolynomial.map φ (aeval P h) = aeval (fun i => MvPolynomial.map φ (P i)) (MvPolynomial.map φ h) := by
  induction h using MvPolynomial.induction_on with
  | C a => simp only [aeval_C,MvPolynomial.algebraMap_eq,map_C]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | mul_X a i ha => rw [map_mul,map_mul,ha,aeval_X,map_mul,map_X,map_mul,aeval_X]

theorem base_change (φ : K →+* L) (P : Fin 2 → Poly K) (h : Poly K) (n : ℕ) :
    MvPolynomial.map φ ((⇑(aeval P))^[n] h) =
      (⇑(aeval (fun i => MvPolynomial.map φ (P i))))^[n] (MvPolynomial.map φ h) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',subst_map,ih]

theorem inverse_map (φ : K →+* L) (P : Fin 2 → Poly K) (hp : CoordinateInverse (aeval P)) :
    CoordinateInverse (aeval (fun i => MvPolynomial.map φ (P i))) := by
  intro i
  obtain ⟨a,b,hb,he⟩ := hp i
  refine ⟨MvPolynomial.map φ a,MvPolynomial.map φ b,?_,?_⟩
  · rw [← subst_map]
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective φ φ.injective)).mpr hb
  · rw [← subst_map,← subst_map,← he,map_mul,map_X]

theorem descend [CharZero K] (core : FiniteBase)
    (P : Fin 2 → Poly K) (hp : CoordinateInverse (aeval P))
    (x : Fin 2 → K) (H : Finset (Poly K)) : Zeros P x H := by
  classical
  choose a b hb he using hp
  let T := H ∪ Finset.univ.image P ∪ Finset.univ.image a ∪ Finset.univ.image b
  let S := (Finset.univ.image x) ∪ T.biUnion MvPolynomial.coeffs
  let F := IntermediateField.adjoin ℚ (S : Set K)
  let φ := F.val.toRingHom
  have hx (i : Fin 2) : x i ∈ F := IntermediateField.subset_adjoin _ _ (by simp [S])
  let y : Fin 2 → F := fun i => ⟨x i,hx i⟩
  have lift (h : Poly K) (hh : h ∈ T) : ∃ g : Poly F, MvPolynomial.map φ g = h := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    exact ⟨⟨c,IntermediateField.subset_adjoin _ _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨h,hh,hc⟩))⟩,rfl⟩
  choose Q hQ using fun i => lift (P i) (by simp [T])
  choose A hA using fun i => lift (a i) (by simp [T])
  choose B hB using fun i => lift (b i) (by simp [T])
  choose G hG using fun h : H => lift h.val (by simp [T,h.property])
  have eq : (fun i => MvPolynomial.map φ (Q i)) = P := funext hQ
  have hq : CoordinateInverse (aeval Q) := by
    intro i
    refine ⟨A i,B i,fun h => hb i ?_,MvPolynomial.map_injective φ φ.injective ?_⟩
    · have h' := congrArg (MvPolynomial.map φ) h
      rwa [subst_map,eq,hB,map_zero] at h'
    · rw [map_mul,subst_map,subst_map,eq,map_X,hA,hB,he]
  have hfg : (⊤ : IntermediateField ℚ F).FG := IntermediateField.fg_top_iff.mpr
    (IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_finset S))
  have h := core F hfg Q hq y (range G)
  have ev (n : ℕ) (g : Poly F) :
      eval x ((⇑(aeval P))^[n] (MvPolynomial.map φ g)) =
        φ (eval y ((⇑(aeval Q))^[n] g)) := by
    rw [← eq,← base_change,show x = φ ∘ y from rfl,eval_map,eval₂_comp]
  have same (n : ℕ) : (∀ g ∈ (H : Set (Poly K)), eval x ((⇑(aeval P))^[n] g) = 0) ↔
      ∀ g ∈ range G, eval y ((⇑(aeval Q))^[n] g) = 0 := by
    rw [Set.forall_mem_range]
    constructor
    · intro e i
      rw [← map_eq_zero_iff φ φ.injective,← ev,hG]
      exact e _ i.property
    · intro e g hg
      rw [← show MvPolynomial.map φ (G ⟨g,hg⟩) = g from hG _,ev,e,map_zero]
  unfold Zeros
  simp only [same]
  exact h

theorem all_points [CharZero K] (core : FiniteBase)
    (P : Fin 2 → Poly K) (hp : CoordinateInverse (aeval P))
    (x : PrimeSpectrum (Poly K)) (Y : Set (PrimeSpectrum (Poly K))) (hy : IsClosed Y) :
    Visits (PrimeSpectrum.comap (aeval (R := K) P).toRingHom) x Y := by
  classical
  obtain ⟨I,rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hy
  obtain ⟨H,hH⟩ := (isNoetherianRing_iff_ideal_fg (Poly K)).mp inferInstance I
  rw [← hH,PrimeSpectrum.zeroLocus_span]
  let F := x.asIdeal.ResidueField
  let ψ := algebraMap (Poly K) F
  let φ := ψ.comp (C : K →+* Poly K)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let u : Fin 2 → F := fun i => ψ (X i)
  let Q := fun i => MvPolynomial.map φ (P i)
  have h := descend core Q (inverse_map φ P hp) u (H.image (MvPolynomial.map φ))
  have ev (g : Poly K) : eval u (MvPolynomial.map φ g) = ψ g := by
    induction g using MvPolynomial.induction_on with
    | C a => rw [map_C,eval_C]; rfl
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
    | mul_X a i ha => rw [map_mul,map_mul,ha,map_X,eval_X,map_mul]
  let f := PrimeSpectrum.comap (aeval (R := K) P).toRingHom
  have eq (n : ℕ) : f^[n] x ∈ PrimeSpectrum.zeroLocus (H : Set (Poly K)) ↔
      ∀ g ∈ (H.image (MvPolynomial.map φ) : Set (Poly F)), eval u ((⇑(aeval Q))^[n] g) = 0 := by
    rw [Finset.coe_image,Set.forall_mem_image]
    change (∀ g ∈ (H : Set (Poly K)), g ∈ (f^[n] x).asIdeal) ↔ _
    refine forall_congr' fun g => forall_congr' fun _ => ?_
    unfold f Q
    rw [comap_mem,← base_change,ev]
    exact Ideal.algebraMap_residueField_eq_zero.symm
  change PeriodicTail (fun n => f^[n] x ∈ PrimeSpectrum.zeroLocus (H : Set (Poly K)))
  simp only [eq]
  exact h

end DML.Plane
