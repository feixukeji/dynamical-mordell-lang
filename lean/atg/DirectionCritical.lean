module

public import LinearPencil
public import CurveTrace
public import CanonicalEtale
public import LatePrime

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Order TopologicalSpace Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Vojta.Geometry DML.Ramification

def DirectionLate {X : Scheme.{0}} (b : X ⟶ X) (x : X) (n : ℕ) : Prop :=
  (∀ y, b y = (⇑b)^[n+1] x → b.EtaleAt y) ∧
  (∀ z, ¬ b.EtaleAt z → ∀ j : ℕ, (⇑b)^[j+1] z = (⇑b)^[n+1] x →
    (⇑b)^[j] z = (⇑b)^[n] x)

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (b : source K ⟶ source K) [IsFinite b] [IsDominant b] (hb : b ≫ lineBase K = lineBase K)

include hb in
omit [IsAlgClosed K] [IsFinite b] in
theorem direction_critical_finite_closed :
    {z : source K | ¬ b.EtaleAt z}.Finite ∧
      {z : source K | ¬ b.EtaleAt z} ⊆ closedPoints (source K) := by
  have := Line.integral_source K
  have : IsProjective (lineBase K) := inferInstance
  have := IsProjective.isProper (lineBase K)
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType (lineBase K)
  have := LocallyOfFiniteType.jacobsonSpace (lineBase K)
  have hs := Line.source_smooth K
  have ho : IsOpen {z | b.EtaleAt z} :=
    isOpen_iff_mem_nhds.mpr fun _ hz => Scheme.Hom.EtaleAt.eventually hz
  apply finite_closed_curve (Line.source_dim K) ho.isClosed_compl
  intro he
  exact (he.ge (mem_univ (genericPoint (source K)))) (DML.etale_generic (lineBase K) hs b hb)

def linePostcritical {X : Scheme.{0}} (b : X ⟶ X) : Set X :=
  ⋃ n : ℕ, (⇑b)^[n+1] '' {z | ¬ b.EtaleAt z}

def LinePCF {X : Scheme.{0}} (b : X ⟶ X) : Prop := (linePostcritical b).Finite

private theorem finite_orbit_of_repeat {A : Type*} (g : A → A) (x : A)
    {m n : ℕ} (hmn : m < n) (he : g^[m] x = g^[n] x) :
    (Set.range (fun k : ℕ => g^[k] x)).Finite := by
  have hs (k : ℕ) : ∃ j < n, g^[k] x = g^[j] x := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < n
      · exact ⟨k,hk,rfl⟩
      · have hn : n ≤ k := by omega
        have hj : k - n + m < k := by omega
        obtain ⟨j,hj',hj''⟩ := ih _ hj
        refine ⟨j,hj',?_⟩
        calc
          g^[k] x = g^[k-n] (g^[n] x) := by rw [← iterate_add_apply, Nat.sub_add_cancel hn]
          _ = g^[k-n+m] x := by rw [iterate_add_apply, he]
          _ = _ := hj''
  refine ((finite_Iio n).image (fun k => g^[k] x)).subset ?_
  rintro _ ⟨k,rfl⟩
  obtain ⟨j,hj,he⟩ := hs k
  exact ⟨j,hj,he.symm⟩

include hb in
omit [IsAlgClosed K] [IsFinite b] in
theorem exists_wandering_critical (h : ¬ LinePCF b) :
    ∃ x : source K, IsClosed {x} ∧ ¬ b.EtaleAt x ∧
      Function.Injective (fun n : ℕ => (⇑b)^[n] x) := by
  classical
  obtain ⟨hc,hcl⟩ := direction_critical_finite_closed b hb
  by_contra! hn
  apply h
  have horb (x : source K) (hx : ¬ b.EtaleAt x) :
      (Set.range (fun n : ℕ => (⇑b)^[n] x)).Finite := by
    have hni := hn x (hcl hx) hx
    obtain ⟨m,n,he,hne⟩ := Function.not_injective_iff.mp hni
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact finite_orbit_of_repeat b x hlt he
    · exact finite_orbit_of_repeat b x hgt he.symm
  apply (hc.biUnion (fun x hx => horb x hx)).subset
  rintro y hy
  obtain ⟨n,x,hx,rfl⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion₂.mpr ⟨x,hx,⟨n+1,rfl⟩⟩

include hb in
omit [IsAlgClosed K] [IsFinite b] in
theorem direction_late (x : source K)
    (hi : Function.Injective (fun n : ℕ => (⇑b)^[n] x)) :
    ∀ᶠ n in atTop, DirectionLate b x n := by
  have hc := (direction_critical_finite_closed b hb).1
  have hinj : Function.Injective (fun n : ℕ => (⇑b)^[n+1] x) :=
    fun _ _ he => Nat.succ.inj (hi he)
  filter_upwards [avoids_finite hinj (hc.image b), last_step b x hi hc] with n hn hl
  refine ⟨fun y hy => ?_, fun z hz j he => hl z hz j he⟩
  by_contra hy'
  exact hn ⟨y,hy',hy⟩

theorem direction_etale_history {X : Scheme.{0}} (f : X ⟶ X) {x : X} {n : ℕ}
    (hn : DirectionLate f x n) (y : X) (l : ℕ)
    (he : (⇑f)^[l+1] y = (⇑f)^[n+1] x)
    (hne : (⇑f)^[l] y ≠ (⇑f)^[n] x) :
    (morphismIterate f (l+1)).EtaleAt y := by
  have all (a : ℕ) (ha : a ≤ l) : (morphismIterate f a).EtaleAt y := by
    induction a with
    | zero => rw [morphismIterate]; exact Scheme.Hom.etaleAt _ _
    | succ a ih =>
      rw [morphismIterate]
      apply (ih (by omega)).comp
      rw [iterate_apply]
      by_contra h
      apply hne
      have hh := hn.2 _ h (l-a) (by
        rw [← iterate_add_apply, show l-a+1+a = l+1 by omega, he])
      rwa [← iterate_add_apply, Nat.sub_add_cancel (by omega : a ≤ l)] at hh
  rw [morphismIterate]
  apply (all _ le_rfl).comp
  rw [iterate_apply]
  exact hn.1 _ (by rwa [← iterate_succ_apply' (⇑f)])

end DML.ProjectivePlane
