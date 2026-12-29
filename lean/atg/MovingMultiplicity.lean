import MovingContact

/-! Multiplicity comparison for a step which moves a boundary line. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function
open scoped ENat
variable {f : space K ⟶ space K} {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
open OAI.NumberTheory.Transcendence.MixedTate

private theorem moving_min {D E a b e d : ℕ} (hd : 1 < d) (he : d < e)
    (hD : 1 < D) (hE : 1 < E) (h : e*E = d*D) (ha : D ≤ d*a) (hb : D ≤ e*b)
    (h' : D < d*a ∨ D < e*b) :
    D ≤ d*min D a ∧ E ≤ d*min E b ∧ (D < d*min D a ∨ E < d*min E b) := by
  have hd' : 0 < d := by omega
  have he' : 0 < e := by omega
  have heq : e*(d*b) = d*(e*b) := mul_left_comm ..
  have hb' : E ≤ d*b := by
    apply Nat.le_of_mul_le_mul_left _ he'
    rw [h,heq]
    exact Nat.mul_le_mul_left d hb
  have hD' : D < d*D := by simpa using Nat.mul_lt_mul_of_pos_right hd (show 0 < D by omega)
  have hE' : E < d*E := by simpa using Nat.mul_lt_mul_of_pos_right hd (show 0 < E by omega)
  have hmin (x y : ℕ) : d * min x y = min (d*x) (d*y) := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,min_eq_left (Nat.mul_le_mul_left d h)]
    rw [min_eq_right h,min_eq_right (Nat.mul_le_mul_left d h)]
  rw [hmin,hmin]
  refine ⟨le_min hD'.le ha,le_min hE'.le hb',?_⟩
  rcases h' with h'|h'
  · exact Or.inl (lt_min hD' h')
  right
  refine lt_min hE' (lt_of_not_ge fun hn => ?_)
  have hh := Nat.mul_le_mul_left e hn
  rw [h,heq] at hh
  exact (Nat.mul_lt_mul_of_pos_left h' hd').not_ge hh

include hf hd hp in
theorem moving_multiplicity (c : NormalizedChain (base K) f) (i : ℕ)
    (z : c.E (i+1)) (hz : IsClosed {z}) (hc : IsClosed {c.ν (i+1) z})
    (hct : IsClosed {c.ν i (c.step i z)})
    (hbig : d < coverDegree (c.step i))
    (hlen : localLength (c.step i) z = (coverDegree (c.step i):ℕ∞))
    (hi : 1 < c.deg (hyperplane K) i) (hj : 1 < c.deg (hyperplane K) (i+1))
    (l m r : Line K) (hlr : l.carrier ≠ r.carrier) (hmr : m.carrier ≠ r.carrier)
    (hl : c.places l.carrier (i+1) = {z}) (hm : c.places m.carrier i = {c.step i z})
    (hr : c.ν (i+1) z ∈ r.carrier) (hr' : c.ν i (c.step i z) ∈ r.carrier)
    {s s' t : (space K).Raw}
    (hs : (hyperplane K).Reg s) (hs' : (hyperplane K).Reg s') (ht : (hyperplane K).Reg t)
    (es : ∀ p, ¬ IsUnit (s p) ↔ p ∈ l.carrier)
    (es' : ∀ p, ¬ IsUnit (s' p) ↔ p ∈ m.carrier)
    (et : ∀ p, ¬ IsUnit (t p) ↔ p ∈ r.carrier)
    (hpow : Associated (f.rawMap s' (c.ν (i+1) z)) (s (c.ν (i+1) z)^d))
    (htrans : ∃ a : (space K).Os (c.ν (i+1) z), IsUnit a ∧
       f.rawMap t (c.ν (i+1) z) - a*t (c.ν (i+1) z)^d ∈ Ideal.span {s (c.ν (i+1) z)}) :
    (c.deg (hyperplane K) (i+1)).toNat ≤ d * (localLength (c.ν (i+1)) z).toNat ∧
    (c.deg (hyperplane K) i).toNat ≤ d * (localLength (c.ν i) (c.step i z)).toNat ∧
    ((c.deg (hyperplane K) (i+1)).toNat < d * (localLength (c.ν (i+1)) z).toNat ∨
      (c.deg (hyperplane K) i).toNat < d * (localLength (c.ν i) (c.step i z)).toNat) := by
  have hpl : c.ν (i+1) z ∈ l.carrier := hl.ge (mem_singleton _)
  have hpm : c.ν i (c.step i z) ∈ m.carrier := hm.ge (mem_singleton _)
  have h₁ := line_pair_germs l r hlr hc hpl hr hs ht es et
  have h₂ := line_pair_germs m r hmr hct hpm hr' hs' ht es' et
  have hns := (ray_degree (c.prime _) (c.curves _) hj z ⟨hs,l,hpl,es⟩).1
  have hns' := (ray_degree (c.prime _) (c.curves _) hi (c.step i z) ⟨hs',m,hpm,es'⟩).1
  have hnt := (ray_degree (c.prime _) (c.curves _) hj z ⟨ht,r,hr,et⟩).1
  have hnt' := (ray_degree (c.prime _) (c.curves _) hi (c.step i z) ⟨ht,r,hr',et⟩).1
  have hsD := (c.curves (i+1)).contact_single z hs hns es hl
  have hsE := (c.curves i).contact_single _ hs' hns' es' hm
  have hu : IsClosed {c.step i z} := by simpa using (c.step i).isClosedMap _ hz
  have hmD := (c.curves (i+1)).contact_minimum z hz hns hnt h₁
  have hmE := (c.curves i).contact_minimum _ hu hns' hnt' h₂
  have hstep := (c.curves (i+1)).moving_contact (c.curves i) f (c.step i) (c.comm i)
    hf z hz hc (by omega : 0 < d) hlen hpow htrans hns hnt hnt' hbig h₁
  rw [hsD] at hmD hstep
  rw [hsE] at hmE
  have hrel : coverDegree (c.step i) * (c.deg (hyperplane K) i).toNat =
      d * (c.deg (hyperplane K) (i+1)).toNat := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    exact c.relation hf hp i
  rw [hmD,hmE]
  exact moving_min hd hbig (by omega) (by omega) hrel hstep.1 hstep.2.1 hstep.2.2

end DML.ProjectivePlane
