module
public import StablePlaces

@[expose] public section
namespace DML.Ramification
open Function Set Filter

theorem boundary_repeat {A : Type} (f : A → A) (S : ℕ → Set A)
    (step : ∀ i, f '' S (i+1) = S i) {T : Set A}
    (hT : T.Finite) (hit : ∃ᶠ i in Filter.atTop, S i ⊆ T) :
    ∃ r : ℕ, 0 < r ∧ ∀ i, S (i+r) = S i ∧ ∀ x ∈ S i, f^[r] x = x := by
  classical
  have back (i k : ℕ) : f^[k] '' S (i+k) = S i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show i + (k+1) = (i+k)+1 by omega, iterate_succ, image_comp, step, ih]
  have hh : ∃ᶠ i in atTop, ∃ B ∈ 𝒫 T, S i = B :=
    hit.mono fun i hi => ⟨S i, hi, rfl⟩
  obtain ⟨B,hB,hfreq⟩ := hT.powerset.frequently_exists.mp hh
  obtain ⟨j,hj⟩ := hfreq.exists
  obtain ⟨l,hl,hl'⟩ := frequently_atTop.mp hfreq (j+1)
  let p := l-j
  have hp : 0 < p := by dsimp [p]; omega
  have hper : f^[p] '' B = B := by
    have hb := back j p
    rw [show j+p = l by dsimp [p]; omega, hl', hj] at hb
    exact hb
  let _ : Finite B := (hT.subset hB).to_subtype
  have hm : MapsTo f^[p] B B := image_subset_iff.mp hper.subset
  let g : B → B := fun x => ⟨f^[p] x, hm x.property⟩
  have hg : Surjective g := by
    intro x
    have hx : (x : A) ∈ f^[p] '' B := hper.symm ▸ x.property
    obtain ⟨y,hy,he⟩ := hx
    exact ⟨⟨y,hy⟩, Subtype.ext he⟩
  let e : Equiv.Perm B := Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hg,hg⟩
  let _ := Fintype.ofFinite B
  let q := Fintype.card (Equiv.Perm B)
  have hq : 0 < q := Fintype.card_pos
  have he : e^q = 1 := pow_card_eq_one
  have hfixB (x : A) (hx : x ∈ B) : f^[p*q] x = x := by
    have hc : Semiconj (Subtype.val : B → A) (⇑e) (f^[p]) := fun _ => rfl
    have hc' := hc.iterate_right q (⟨x,hx⟩ : B)
    rw [← Equiv.Perm.coe_pow, he, Equiv.Perm.coe_one] at hc'
    simpa [iterate_mul] using hc'.symm
  refine ⟨p*q, Nat.mul_pos hp hq, ?_⟩
  have fix (i : ℕ) (x : A) (hx : x ∈ S i) : f^[p*q] x = x := by
    obtain ⟨m,hm,hm'⟩ := frequently_atTop.mp hfreq i
    have hb : f^[m-i] '' B = S i := by
      simpa only [show i + (m-i) = m by omega, hm'] using (back i (m-i))
    have hxi : x ∈ f^[m-i] '' B := hb.symm ▸ hx
    obtain ⟨y,hy,rfl⟩ := hxi
    rw [← iterate_add_apply, Nat.add_comm (p*q), iterate_add_apply, hfixB y hy]
  intro i
  refine ⟨?_, fix i⟩
  have hb := back i (p*q)
  calc
    S (i+p*q) = f^[p*q] '' S (i+p*q) := by
      rw [image_congr (fix (i+p*q)), image_id']
    _ = S i := hb

end DML.Ramification
