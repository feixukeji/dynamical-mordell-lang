module

public import DML.HeightLimit

/-! A height criterion for the λ > δ branch. All assumptions here are
formulated on the original orbit, before selecting subsequences or a
backward chain. -/
@[expose] public section
namespace DML.Height
open Function Filter TopologicalSpace Order
open scoped Topology
variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [T0Space X]
  {f : X → X} {x : X}

/-- The geometric inputs required by the argument. The multiplicative
constant D can include a small positive slack in curve-height comparisons.
The uniform inequality is only used away from a proper closed set. -/
structure Estimates (f : X → X) (x : X) where
  h : ℕ → ℝ
  weight : Set X → ℝ
  exception : Set X
  closed : IsClosed exception
  proper : exception ⊂ hull f x
  D : ℝ
  L : ℝ
  M : ℝ
  C : ℝ
  pos : 0 < D
  gap : D + 1 < L
  positive : ∀ n, 0 < h n
  northcott : Tendsto h atTop atTop
  growth : ∀ n, h (n+1) ≤ M * h n
  three : ∀ n, f^[n] x ∉ exception → L * h (n+1) ≤ h (n+2) + D * h n + C
  degree : ∀ A : IrreducibleCloseds X, height A = 1 → 1 ≤ weight A
  curve : ∀ A : IrreducibleCloseds X, height A = 1 → Often f x A →
    ¬ (A : Set X) ⊆ exception →
    ∀ᶠ n in atTop, f^[n] x ∈ A →
      weight A * h (n+1) ≤ D * weight (closure (f '' (A : Set X))) * h n

theorem no_frequent_curve (hdim : topologicalKrullDim X ≤ 2) (hf : Continuous f)
    (hd : TotallyDense f x) (hi : Injective (fun n : ℕ => f^[n] x))
    (H : Estimates f x) {Y : Set X} (hy : IsClosed Y) (hs : Y ⊂ hull f x) :
    ¬ Often f x Y := by
  intro ho
  obtain ⟨U,hl,hyE,hb⟩ := choose_visits (E := fun n => f^[n] x ∈ H.exception)
    ho H.northcott H.positive H.growth H.pos H.gap H.three
  have pick : ∃ D : Chain f x, ∀ i, Follows U f x i (D.layer i).carrier := by
    rcases hyE with h|h
    · exact selected_chain hdim hf hd hi hl hy hs h
    · exact selected_chain hdim hf hd hi hl H.closed H.proper h
  obtain ⟨D,hit⟩ := pick
  have escape := D.escape hdim hf hd hi hl hit H.closed H.proper
  obtain ⟨u,hu⟩ := limits hb H.positive
  have lim (i : ℕ) := (hu i).2.2
  let w := fun i => H.weight (D.layer i).carrier
  have hw (i : ℕ) : 1 ≤ w i := H.degree _ ((D.layer i).height_one hdim hf hd hi)
  have hr := limit_three (E := fun n => f^[n] x ∈ H.exception) hl H.positive
    H.northcott lim H.three escape
  apply incompatible u w H.pos H.gap (positive_ratio hl H.positive H.growth lim)
    (fun i => (hu i).2.1) hw hr
  filter_upwards [(tendsto_add_atTop_nat 1).eventually escape] with i he
  have hne : ¬ (D.layer (i+1)).carrier ⊆ H.exception := by
    obtain ⟨n,hn,hout⟩ := ((hit (i+1)).and he).exists
    exact fun h => hout (h hn)
  have hc := H.curve _ ((D.layer (i+1)).height_one hdim hf hd hi)
    (D.layer (i+1)).minimal.hits hne
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  apply le_of_tendsto_of_tendsto ((lim i).const_mul (w (i+1)))
    ((lim (i+1)).const_mul (H.D*w i))
  filter_upwards [(eventually_ge_atTop (N+i+1)).filter_mono hl,hit (i+1)] with n hn hmem
  have step := hN (n-(i+1)) (by omega) hmem
  change w (i+1)*H.h (n-(i+1)+1) ≤ H.D*H.weight
    (closure (f '' (D.layer (i+1)).carrier)) * H.h (n-(i+1)) at step
  rw [D.link,show n-(i+1)+1 = n-i by omega] at step
  simpa only [ratio,mul_div_assoc,w] using div_le_div_of_nonneg_right step (H.positive n).le

omit [T0Space X] [NoetherianSpace X] in
theorem dense_class (hd : TotallyDense f x) {s : ℕ} (hs : 0 < s) (j : ℕ) :
    TotallyDense (f^[s]) (f^[j] x) := by
  intro k m hk
  rw [ap_apply,← iterate_mul,hd _ _ (Nat.mul_pos hs hk),hd _ _ hs]

omit [T0Space X] [NoetherianSpace X] [TopologicalSpace X] in
theorem distinct_class (hi : Injective (fun n : ℕ => f^[n] x)) {s : ℕ} (hs : 0 < s)
    (j : ℕ) : Injective (fun n : ℕ => (f^[s])^[n] (f^[j] x)) := by
  intro a b he
  simp only [ap_apply] at he
  exact Nat.eq_of_mul_eq_mul_left hs (Nat.add_right_cancel (hi he))

theorem visits_of_large_step (hdim : topologicalKrullDim X ≤ 2) (hf : Continuous f)
    (hd : TotallyDense f x) (hi : Injective (fun n : ℕ => f^[n] x))
    {s : ℕ} (hs : 0 < s)
    (e : ∀ j : Fin s, Nonempty (Estimates (f^[s]) (f^[j.val] x)))
    {Y : Set X} (hy : IsClosed Y) (hsub : Y ⊂ hull f x) : ¬ Often f x Y := by
  intro ho
  have lower (j : Fin s) : ∀ᶠ n in atTop, f^[s*n+j.val] x ∉ Y := by
    obtain ⟨H⟩ := e j
    have ht := no_frequent_curve hdim (hf.iterate s) (dense_class hd hs j.val)
      (distinct_class hi hs j.val) H hy (by rwa [hd s j.val hs])
    simpa only [ap_apply] using not_frequently.mp ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr lower)
  obtain ⟨n,hn,hy'⟩ := frequently_atTop.mp ho (N*s)
  have h := hN (n/s) ((Nat.le_div_iff_mul_le hs).mpr hn) ⟨n%s,Nat.mod_lt n hs⟩
  rw [Nat.add_comm,Nat.mod_add_div] at h
  exact h hy'

/-- Only the dense return classes in dimension two require height
estimates. Lower-dimensional and non-dominant branches were eliminated
before invoking the criterion. -/
theorem dml_of_estimates (hdim : topologicalKrullDim X ≤ 2) (hf : Continuous f)
    (e : ∀ (k m : ℕ), 0 < k → TotallyDense (f^[k]) (f^[m] x) →
      Injective (fun n : ℕ => (f^[k])^[n] (f^[m] x)) →
      ∀ Z : IrreducibleCloseds X, (Z : Set X) = hull (f^[k]) (f^[m] x) → height Z = 2 →
        ∃ s : ℕ, 0 < s ∧ ∀ j : Fin s, Nonempty
          (Estimates ((f^[k])^[s]) ((f^[k])^[j.val] (f^[m] x))))
    {Y : Set X} (hy : IsClosed Y) : Visits f x Y := by
  by_contra hb
  obtain ⟨k,m,hk,Z,C,h⟩ := obstruction_of_bad hf hy hb
  obtain ⟨s,hs0,H⟩ := e k m hk h.dense h.distinct Z h.support (surface_heights hdim h).1
  have hs : (C : Set X) ⊂ hull (f^[k]) (f^[m] x) := by rw [← h.support]; exact h.strict
  exact visits_of_large_step hdim (hf.iterate k) h.dense h.distinct hs0 H C.isClosed hs h.target.hits

end DML.Height
