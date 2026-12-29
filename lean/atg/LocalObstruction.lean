module

public import Remaining
public import DML.LocalBackward

/-! The local-backward contradiction for a genuine candidate. A local
chart is needed only in a time class with infinitely many of the visits. -/
@[expose] public section
namespace DML
open Filter Function TopologicalSpace Matrix

variable {K : Type} [Field K] [CharZero K]

namespace Candidate
variable (c : Candidate K)

/-- Every time class with infinitely many hits on a fixed layer has an
aperiodic indicator. This uses density of all further progressions. -/
theorem aperiodic {a : ℕ} (ha : 0 < a) (b i : ℕ)
    (hit : ∃ᶠ n in atTop, (⇑c.f)^[a*n+b] c.x ∈ (c.chain.layer i).carrier) :
    ¬ PeriodicTail (fun n => (⇑c.f)^[a*n+b] c.x ∈ (c.chain.layer i).carrier) := by
  rintro ⟨p,hp,he⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨m,hm,hmem⟩ := frequently_atTop.mp hit N
  apply (c.chain.layer i).proper.2
  rw [← c.dense (a*p) (a*m+b) (Nat.mul_pos ha hp)]
  apply hull_subset (c.chain.layer i).minimal.closed
  intro j
  rw [ap_apply,show a*p*j+(a*m+b) = a*(p*j+m)+b by ring]
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_right_comm (p*j)]
    exact (hN _ (by omega : N ≤ p*j+m)).mpr ih

/-- Select a time class after any prescribed prefix. -/
theorem frequent_phase {a : ℕ} (ha : 0 < a) (N i : ℕ) :
    ∃ j : Fin a, ∃ᶠ n in atTop, (⇑c.f)^[a*n+(j.val+N)] c.x ∈ (c.chain.layer i).carrier := by
  by_contra h
  have late : ∀ᶠ n in atTop, ∀ j : Fin a,
      (⇑c.f)^[a*n+(j.val+N)] c.x ∉ (c.chain.layer i).carrier :=
    eventually_all.mpr fun j => not_frequently.mp fun hj => h ⟨j,hj⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp late
  obtain ⟨n,hn,hmem⟩ := frequently_atTop.mp (c.chain.layer i).minimal.hits (m*a+N)
  have he := hm ((n-N)/a) ((Nat.le_div_iff_mul_le ha).mpr (by omega))
    ⟨(n-N)%a,Nat.mod_lt _ ha⟩
  rw [← Nat.add_assoc,Nat.add_comm (a*_),Nat.mod_add_div,Nat.sub_add_cancel (by omega)] at he
  exact he hmem

/-- In a local chart encoding such a phase, *some finite depth* must be
missing among the integral predecessors of the actual orbit point. No
rank condition on the residual linear map is used. -/
theorem bounded_predecessors {a : ℕ} (ha : 0 < a) (b i : ℕ)
    (hit : ∃ᶠ n in atTop, (⇑c.f)^[a*n+b] c.x ∈ (c.chain.layer i).carrier)
    {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {L S R k ι α : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L] [IsUltrametricDist L]
    [CharZero L] [CommRing R] [CommRing k] [Finite k] [Fintype ι] [DecidableEq ι]
    [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (v : ι → S → L) (hv : ∀ l z, ‖v l z‖ ≤ 1)
    (φ : R →+* L) (hφ : ∀ d, ‖φ d‖ ≤ 1) (red : R →+* k) (π : R)
    (hker : ∀ d, red d = 0 → π ∣ d) (hne : φ π ≠ 0) (hlt : ‖φ π‖ < 1)
    (A : Matrix ι ι R) (G : S → S) (cont : Continuous G)
    (H : ι → S → L) (hH : ∀ l, Local.Expr v (H l))
    (hG : ∀ l z, v l (G z) = (∑ j, φ (A l j) * v j z) + φ π * H l z)
    (z : S) (T : α → S → L) (hT : ∀ t, Local.Expr v (T t))
    (rep : ∀ n : ℕ, (⇑c.f)^[a*n+b] c.x ∈ (c.chain.layer i).carrier ↔
      ∀ t, T t (G^[n] z) = 0) :
    ∀ j : ℕ, ∃ m : ℕ, ∀ y, G^[m] y ≠ G^[j] z := by
  intro j
  by_contra! h
  let Y := {w | ∀ t, T t w = 0}
  have hd := Local.backward_dml hp hv φ hφ red hker A hne hlt G cont H hH hG (G^[j] z) h T hT
    (Y := Y) (fun _ => Iff.rfl)
  have first := Visits.of_shift j hd
  apply c.aperiodic ha b i hit
  simp only [rep]
  exact first

end Candidate

/-- A common neighborhood on the normalization with sections of unbounded
depth already contradicts a finite predecessor bound at each actual visit.
Sections may vary with depth and need not form a compatible family. -/
theorem obstruct_disc {S V : Type*} [TopologicalSpace V] {G : S → S} {z : S}
    (bounds : ∀ j : ℕ, ∃ m : ℕ, ∀ y, G^[m] y ≠ G^[j] z)
    (η : V → S) (τ : ℕ → ℕ) (vis : ℕ → V)
    (he : ∀ j, η (vis j) = G^[τ j] z)
    (v : V) (hv : Tendsto vis atTop (nhds v)) (B : Set V) (hb : B ∈ nhds v) :
    ∃ m : ℕ, ∀ d ≥ m, ¬ ∃ s : V → S, ∀ w ∈ B, G^[d] (s w) = η w := by
  obtain ⟨j,hj⟩ := (hv.eventually (show ∀ᶠ w in nhds v, w ∈ B from hb)).exists
  obtain ⟨m,hm⟩ := bounds (τ j)
  refine ⟨m,fun d hd => ?_⟩
  rintro ⟨s,hs⟩
  apply hm (G^[d-m] (s (vis j)))
  rw [← Function.iterate_add_apply,Nat.add_sub_of_le hd,hs _ hj,he]

end DML
