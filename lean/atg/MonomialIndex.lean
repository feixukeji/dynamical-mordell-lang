module

public import PreparedParameter

/-! Tame monomial ramification at a possibly singular plane branch.
Two ambient parameters pulled to d-th powers up to units force the
ramification index on the normalization to divide d. All approximations
take place in the source DVR to arbitrarily prescribed finite order. -/
@[expose] public noncomputable section
namespace DML.Ramification
open IsLocalRing IsDiscreteValuationRing
open scoped ENat
variable {K A R S : Type} [Field K] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]

variable [Algebra K R] [CharZero K] [IsAlgClosed K]
    [CommRing A] [IsLocalRing A]

def PowerRelation (F : A →+* R) (G : S →+* R) (d : ℕ) (x : A) : Prop :=
  ∃ (r : S) (v : A), IsUnit v ∧ (F x)^d = G r * F v

omit [IsLocalRing A] in
theorem index_of_lifting (σ : K →+* S)
    (F : A →+* R) (G : S →+* R) [IsLocalHom G]
    (hG : ∀ k : K, G (σ k) = algebraMap K R k)
    (hrS : ∀ a : S, ∃ k : K, a - σ k ∈ maximalIdeal S)
    (hrR : ∀ a : R, ∃ k : K, a - algebraMap K R k ∈ maximalIdeal R)
    (hgen : ∀ r : R, ∃ a b : A, F b ≠ 0 ∧ r * F b = F a)
    {p : S} (hp : Irreducible p) {e d : ℕ} (he : 0 < e) (hd : 0 < d)
    (hT : addVal R (G p) = e) (P : Subalgebra K R → ℕ → Prop)
    (zero : ∀ B, P B 0)
    (step : ∀ (B : Subalgebra K R) (n : ℕ), (∀ a, Near B n (F a)) → P B n →
      (∀ x : R, x ∈ maximalIdeal R →
        (∃ (r : S) (v : R), IsUnit v ∧ Near B n v ∧ x^d = G r * v) →
          Near B (n+1) x) → (∀ a, Near B (n+1) (F a)) ∧ P B (n+1)) :
    e ∣ d := by
  let h := e / e.gcd d
  have hpos : 0 < h := Nat.div_pos (Nat.gcd_le_left d he) (Nat.gcd_pos_of_pos_left d he)
  have hdvd : h ∣ e := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left e d)
  suffices h = 1 by
    have heq : e = e.gcd d := by
      exact (calc
        e = h * e.gcd d := (Nat.div_mul_cancel (Nat.gcd_dvd_left e d)).symm
        _ = e.gcd d := by rw [this,one_mul])
    exact heq.symm ▸ Nat.gcd_dvd_right e d
  apply index_one (K := K) F hpos hgen
  intro N
  obtain ⟨t,w,ht,hw,htw,hw'⟩ := prepared_parameter hrR he hT N
  let B := Algebra.adjoin K ({t^h} : Set R)
  have hpow : t^h ∈ B := Algebra.subset_adjoin (Set.mem_singleton _)
  have hW : Near B N w := ⟨1,B.one_mem,hw'⟩
  have hp' : Near B N (G p) := by
    rw [htw]
    exact (Near.exact_mem (adjoin_multiple t hdvd)).mul hW
  have htarget := near_target B σ G hG hrS hp.maximalIdeal_eq hp'
  refine ⟨t,ht,?_⟩
  suffices ∀ n ≤ N, (∀ a, Near B n (F a)) ∧ P B n from (this N le_rfl).1
  intro n
  induction n with
  | zero => exact fun _ => ⟨fun _ => Near.initial _ _,zero B⟩
  | succ n ih =>
    intro hn
    have hle : n ≤ N := by omega
    obtain ⟨low,aux⟩ := ih hle
    exact step B n low aux fun _ hm hx => approximate_parameter hrR hp he hd ht hw htw
      B hpow (Ideal.pow_le_pow_right hle hw') (fun b => (htarget b).weaken hle) hm hx

theorem monomial_index (ι : K →+* A) (σ : K →+* S)
    (F : A →+* R) [IsLocalHom F] (G : S →+* R) [IsLocalHom G]
    (hF : ∀ k : K, F (ι k) = algebraMap K R k)
    (hG : ∀ k : K, G (σ k) = algebraMap K R k)
    (hrA : ∀ a : A, ∃ k : K, a - ι k ∈ maximalIdeal A)
    (hrS : ∀ a : S, ∃ k : K, a - σ k ∈ maximalIdeal S)
    (hrR : ∀ a : R, ∃ k : K, a - algebraMap K R k ∈ maximalIdeal R)
    (hgen : ∀ r : R, ∃ a b : A, F b ≠ 0 ∧ r * F b = F a)
    {x y : A} (hm : maximalIdeal A = Ideal.span {x} ⊔ Ideal.span {y})
    {p : S} (hp : Irreducible p) {e d : ℕ} (he : 0 < e) (hd : 0 < d)
    (hT : addVal R (G p) = e) (hx : PowerRelation F G d x) (hy : PowerRelation F G d y) :
    e ∣ d := by
  have hmx : F x ∈ maximalIdeal R := by
    change x ∈ Ideal.comap F (maximalIdeal R)
    rw [maximalIdeal_comap,hm]
    exact Ideal.mem_sup_left (Ideal.subset_span rfl)
  have hmy : F y ∈ maximalIdeal R := by
    change y ∈ Ideal.comap F (maximalIdeal R)
    rw [maximalIdeal_comap,hm]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  apply index_of_lifting σ F G hG hrS hrR hgen hp he hd hT (fun _ _ => True)
    (fun _ => trivial)
  intro B n low _ lift
  have next (a : A) (ha : F a ∈ maximalIdeal R) (hrel : PowerRelation F G d a) :
      Near B (n+1) (F a) := by
    obtain ⟨r,v,hv,hv'⟩ := hrel
    exact lift _ ha ⟨r,F v,hv.map F,low v,hv'⟩
  exact ⟨near_parameters F B ι hF hrA hm low hmx hmy (next x hmx hx) (next y hmy hy),trivial⟩

end DML.Ramification
