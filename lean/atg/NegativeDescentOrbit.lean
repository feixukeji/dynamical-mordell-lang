module

public import NegativeOrbit

/-! The periodicity argument only needs a strict numerical decrease
away from a finite set of ramified points. -/
@[expose] public section
namespace DML.Ramification
open Function Set Filter

theorem finite_decrease_orbit {A : Type} (f : A → A) (N R : Set A)
    (hmap : MapsTo f N N) (hinj : InjOn f N) (hf : R.Finite)
    (h : A → ℤ) (hpos : ∀ x ∈ N, 0 < h x)
    (hdec : ∀ x ∈ N, x ∉ R → h (f x) < h x) :
    ∀ x ∈ N, ∃ n : ℕ, 0 < n ∧ f^[n] x = x ∧ ∃ k : ℕ, k<n ∧ f^[k] x ∈ R := by
  classical
  have hmem (x : A) (hx : x ∈ N) (n : ℕ) : f^[n] x ∈ N := hmap.iterate n hx
  have hstep (n : ℕ) : InjOn f^[n] N := by
    induction n with
    | zero => exact fun _ _ _ _ h => h
    | succ n ih =>
      intro x hx y hy he
      rw [iterate_succ_apply',iterate_succ_apply'] at he
      exact ih hx hy (hinj (hmem x hx n) (hmem y hy n) he)
  intro x hx
  have hnon : ¬ Injective (fun i : ℕ => f^[i] x) := by
    intro hI
    have hh := (hf.preimage hI.injOn).eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at hh
    obtain ⟨N₀,hN⟩ := eventually_atTop.mp hh
    have bound (n : ℕ) : h (f^[N₀+n] x) + (n:ℤ) ≤ h (f^[N₀] x) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hd := hdec _ (hmem x hx (N₀+n)) (hN (N₀+n) (by omega))
        rw [show N₀+n.succ=(N₀+n).succ by omega,iterate_succ_apply']
        push_cast
        omega
    have hb := bound ((h (f^[N₀] x)).toNat)
    have h₁ := hpos _ (hmem x hx N₀)
    have h₂ := hpos _ (hmem x hx (N₀+(h (f^[N₀] x)).toNat))
    omega
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hnon
  have aux (i j : ℕ) (hlt : i<j) (he : f^[i] x = f^[j] x) :
      ∃ k : ℕ, 0<k ∧ f^[k] x = x := by
    refine ⟨j-i,by omega,?_⟩
    apply hstep i (hmem x hx _) hx
    rw [← iterate_add_apply,show i+(j-i)=j by omega]
    exact he.symm
  obtain ⟨n,hn,hr⟩ := (lt_or_gt_of_ne hne).elim (fun h => aux i j h hij) (fun h => aux j i h hij.symm)
  refine ⟨n,hn,hr,?_⟩
  by_contra! hR
  have bound (k : ℕ) (hk : k ≤ n) : h (f^[k] x) + (k:ℤ) ≤ h x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt := hdec _ (hmem x hx k) (hR k (by omega))
      rw [iterate_succ_apply']
      push_cast
      have := ih (by omega)
      omega
  have hb := bound n le_rfl
  rw [hr] at hb
  omega

theorem finite_of_periodic_meets {A : Type} (f : A → A) (N R : Set A)
    (hmap : MapsTo f N N) (hfin : R.Finite)
    (hper : ∀ x ∈ N, ∃ n : ℕ, 0 < n ∧ f^[n] x = x ∧ ∃ k : ℕ, k<n ∧ f^[k] x ∈ R) :
    N.Finite := by
  have hR : (R ∩ N).Finite := hfin.inter_of_left N
  suffices hh : (⋃ y ∈ R ∩ N, range (fun n => f^[n] y)).Finite by
    apply hh.subset
    intro x hx
    obtain ⟨n,hn,he,k,hk,hR'⟩ := hper x hx
    refine mem_iUnion₂.mpr ⟨f^[k] x,⟨hR',hmap.iterate k hx⟩,n-k,?_⟩
    change f^[n-k] (f^[k] x) = x
    rw [← iterate_add_apply,show n-k+k=n by omega]
    exact he
  apply hR.biUnion
  intro y hy
  obtain ⟨n,hn,he,_⟩ := hper y hy.2
  apply ((Set.finite_Iio n).image (fun k => f^[k] y)).subset
  rintro _ ⟨m,rfl⟩
  have hn' : m % n < n := Nat.mod_lt _ hn
  refine ⟨m%n,hn',?_⟩
  have hfix : f^[n*(m/n)] y = y := by
    rw [iterate_mul]
    exact iterate_fixed he _
  calc
    f^[m%n] y = f^[m%n] (f^[n*(m/n)] y) := by rw [hfix]
    _ = f^[m] y := by rw [← iterate_add_apply,Nat.mod_add_div]

end DML.Ramification
