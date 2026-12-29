import TransverseBound

/-! Every marked branch satisfies the transverse bound, including
the initial layers where the map on marked places can ramify differently. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function
open scoped ENat
variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (l : Line K) (hl : (⇑f) ⁻¹' l.carrier = l.carrier)
open OAI.NumberTheory.Transcendence.MixedTate
include hf hd hp hl

theorem MarkedWitness.transverse (w : MarkedWitness f l d) (m : Line K)
    (hne : l.carrier ≠ m.carrier) {t : (space K).Raw} (ht : (hyperplane K).Reg t)
    (he : ∀ p, ¬ IsUnit (t p) ↔ p ∈ m.carrier)
    (i : ℕ) (z : w.c.E i) (hz : z ∈ w.c.places l.carrier i)
    (hm : w.c.ν i z ∈ m.carrier) :
    (w.c.ν i).rawMap w.s z ∣ ((w.c.ν i).rawMap t z)^d := by
  let c := w.c
  let P (j : ℕ) := ∀ a : c.E j, a ∈ c.places l.carrier j → c.ν j a ∈ m.carrier →
    (c.ν j).rawMap w.s a ∣ ((c.ν j).rawMap t a)^d
  have step (j : ℕ) (h : P (j+1)) : P j := by
    intro a ha ham
    have hcent : c.ν j a ∈ c.centres l.carrier 0 := by
      rw [← w.constant j]
      exact mem_image_of_mem _ ha
    obtain ⟨_,_,_,hsing,_⟩ := w.maximal _ hcent
    obtain ⟨b,hb,rfl⟩ := (c.places_image hl j).ge ha
    have hbp : c.ν (j+1) b = c.ν j (c.step j b) := by
      apply hsing.le
      change f (c.ν (j+1) b) = _
      rw [← Scheme.Hom.comp_apply,← c.comm,Scheme.Hom.comp_apply]
    have hbm : c.ν (j+1) b ∈ m.carrier := hbp.symm ▸ ham
    have hcent' : c.ν (j+1) b ∈ c.centres l.carrier 0 := hbp.symm ▸ hcent
    obtain ⟨hc,_,_,hs,_⟩ := w.maximal _ hcent'
    obtain ⟨u,hu,hu'⟩ := transverse_mod_line hf hp l m hne hl hc hb hbm hs
      w.regular ht w.equation he
    exact transverse_dvd_target (c.curves _) (c.curves _) (c.step j) (c.comm j) b
      (c.place_isClosed w.off l.closed _ b hb) w.power u hu hu' (h b hb hbm)
  obtain ⟨N,hN⟩ := c.place_lengths l.closed hl w.low w.off
  obtain ⟨j,hbig,hj,hi⟩ := ((c.step_large hf (ample K) (by omega : 0 < d) hp w.grows).and_eventually
    ((eventually_ge_atTop N).and (eventually_ge_atTop i))).exists
  have htop : P (j+1) := by
    intro b hb hbm
    have hcent : c.ν (j+1) b ∈ c.centres l.carrier 0 := by
      rw [← w.constant (j+1)]
      exact mem_image_of_mem _ hb
    obtain ⟨hc,_,_,hs,_⟩ := w.maximal _ hcent
    have hlen : localLength (c.step j) b = (coverDegree (c.step j):ℕ∞) := by
      simpa only [NormalizedChain.down,Nat.add_zero,Category.comp_id] using hN j hj 1 b hb
    exact transverse_dvd_of_large hf hd hp (c.curves _) (c.curves _) (c.step j) (c.comm j)
      b (c.place_isClosed w.off l.closed _ b hb) hc hlen l m hne hl hb hbm hs
      w.regular ht w.equation he w.power hbig
  have hbase : P i := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i ≤ j+1 by omega)
    rw [hk] at htop
    exact (show ∀ k, P (i+k) → P i from by
      intro r
      induction r with
      | zero => exact id
      | succ r ih => exact fun hh => ih (step _ hh)) k htop
  exact hbase z hz hm

end DML.ProjectivePlane
