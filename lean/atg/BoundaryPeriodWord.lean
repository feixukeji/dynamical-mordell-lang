module

public import BoundaryRepeat

@[expose] public section
namespace DML.Ramification
open Set Function Filter

private theorem word_back {A : Type} (F : A → A) (S : ℕ → Set A)
    (hs : ∀ i, F '' S (i+1) = S i) (i k : ℕ) : F^[k] '' S (i+k) = S i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i+k.succ = (i+k)+1 by omega, iterate_succ, image_comp, hs, ih]

theorem boundary_period_word {A : Type} (F : A → A) (S : ℕ → Set A) (Z : Set A)
    (hZ : Z.Finite) (hpre : (F ⁻¹' Z).Finite)
    (hne : ∀ i, (S i).Nonempty) (hs : ∀ i, F '' S (i+1) = S i)
    (hzero : ∃ᶠ i in atTop, ∀ x ∈ S (i+1), x ∈ Z ∨ F x ∈ Z) :
    ∃ r : ℕ, 0 < r ∧
      (∀ i, S (i+r) = S i ∧ ∀ x ∈ S i, F^[r] x = x) ∧
      (∀ i, ∀ x ∈ S i, ∃ z ∈ Z, F^[r] z = z ∧ ∃ k : ℕ, F^[k] z = x) ∧
      ∃ z ∈ Z, F^[r] z = z := by
  classical
  let T := Z ∪ F ⁻¹' Z
  have hit : ∃ᶠ i in atTop, S i ⊆ T := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨i,hi,h⟩ := frequently_atTop.mp hzero N
    exact ⟨i+1,by omega,fun x hx => h x hx⟩
  obtain ⟨r,hr,hR⟩ := boundary_repeat F S hs (hZ.union hpre) hit
  have orbit (i : ℕ) (x : A) (hx : x ∈ S i) :
      ∃ z ∈ Z, F^[r] z = z ∧ ∃ k : ℕ, F^[k] z = x := by
    obtain ⟨j,hij,hj⟩ := frequently_atTop.mp hzero i
    have he : x ∈ F^[j+1-i] '' S (i+(j+1-i)) := by
      rw [word_back F S hs]
      exact hx
    obtain ⟨y,hy,hyx⟩ := he
    have hy' : y ∈ S (j+1) := by simpa only [show i+(j+1-i)=j+1 by omega] using hy
    rcases hj y hy' with hyz | hyz
    · exact ⟨y,hyz,(hR (j+1)).2 y hy',j+1-i,hyx⟩
    · have hfy : F y ∈ S j := (hs j).le ⟨y,hy',rfl⟩
      refine ⟨F y,hyz,(hR j).2 _ hfy,j-i,?_⟩
      rw [← iterate_succ_apply, show (j-i).succ = j+1-i by omega]
      exact hyx
  obtain ⟨x,hx⟩ := hne 0
  obtain ⟨z,hz,hzr,_⟩ := orbit 0 x hx
  exact ⟨r,hr,hR,orbit,⟨z,hz,hzr⟩⟩

def alternatingStep {K : Type} (P Q : K → K) (x : K × Fin 2) : K × Fin 2 :=
  if x.2 = 0 then (P x.1, 1) else (Q x.1, 0)

theorem alternating_boundary_period {K : Type} [Zero K] (P Q : K → K)
    (hp : (P ⁻¹' {0}).Finite) (hq : (Q ⁻¹' {0}).Finite)
    (S : ℕ → Set (K × Fin 2)) (hne : ∀ i, (S i).Nonempty)
    (hs : ∀ i, alternatingStep P Q '' S (i+1) = S i)
    (hz : ∃ᶠ i in atTop, ∀ x ∈ S (i+1), x.1 = 0 ∨ (alternatingStep P Q x).1 = 0) :
    ∃ r : ℕ, 0 < r ∧
      (∀ i, S (i+r) = S i ∧ ∀ x ∈ S i, (alternatingStep P Q)^[r] x = x) ∧
      (∀ i, ∀ x ∈ S i, ∃ j : Fin 2, (alternatingStep P Q)^[r] (0,j) = (0,j) ∧
        ∃ k : ℕ, (alternatingStep P Q)^[k] (0,j) = x) ∧
      ∃ j : Fin 2, (alternatingStep P Q)^[r] (0,j) = (0,j) := by
  classical
  let F := alternatingStep P Q
  let Z : Set (K × Fin 2) := {(0,0),(0,1)}
  have memZ (x : K × Fin 2) : x ∈ Z ↔ x.1 = 0 := by
    rcases x with ⟨x,j⟩
    fin_cases j <;> simp [Z]
  have hpre : (F ⁻¹' Z).Finite := by
    apply ((hp.union hq).prod (Set.toFinite (Set.univ : Set (Fin 2)))).subset
    rintro ⟨x,j⟩ hx
    have hx' : (F (x,j)).1 = 0 := (memZ _).mp hx
    fin_cases j <;> simp [F, alternatingStep] at hx' <;> simp [hx']
  obtain ⟨r,hr,hR,hO,hE⟩ := boundary_period_word F S Z (Set.toFinite _) hpre hne hs
    (hz.mono fun i hi x hx => (hi x hx).imp (fun h => (memZ _).mpr h)
      (fun h => (memZ _).mpr h))
  have zpair (z : K × Fin 2) (hz : z ∈ Z) : ∃ j : Fin 2, z = (0,j) := by
    exact ⟨z.2, Prod.ext ((memZ _).mp hz) rfl⟩
  refine ⟨r,hr,hR,?_,?_⟩
  · intro i x hx
    obtain ⟨z,hz,hrz,k,hk⟩ := hO i x hx
    obtain ⟨j,rfl⟩ := zpair z hz
    exact ⟨j,hrz,k,hk⟩
  · obtain ⟨z,hz,hrz⟩ := hE
    obtain ⟨j,rfl⟩ := zpair z hz
    exact ⟨j,hrz⟩

end DML.Ramification
