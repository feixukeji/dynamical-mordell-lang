import WanderingDeterminant

/-! Under the wandering hypothesis of the plane reduction, each
invariant prime has degree one or two. An invariant curve, including
a reducible one, yields a line or a prime conic on an iterate. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]


def InvariantConic (f : space K ⟶ space K) (d : ℕ) : Prop :=
  ∃ (g : PlaneForms f d) (P : Form K) (c : K),
    P.IsHomogeneous 2 ∧ Prime P ∧ c ≠ 0 ∧ g.subst P = C c * P^d ∧
    (⇑f) ⁻¹' zeroSet P = zeroSet P

variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {y : space K} (hy : y ∈ primes f) (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] y))
include hf hd hp hy hi

theorem line_or_conic {x : space K} (hx : Order.height x = 1)
    (hs : (⇑f) ⁻¹' {x} = {x}) :
    (∃ l : Line K, (⇑f) ⁻¹' l.carrier = l.carrier) ∨ InvariantConic f d := by
  obtain ⟨g⟩ := exists_planeForms f hp
  obtain ⟨m,P,c,hm,hP,h,hc,hcut,he⟩ := prime_power_identity hf (by omega) hp hx hs g
  have hne : y ≠ x := by
    intro e
    have hfix : f y = y := e.symm ▸ (show f x = x from hs.ge (mem_singleton _))
    exact (by decide : (1:ℕ) ≠ 0) (hi (show (⇑f)^[1] y = (⇑f)^[0] y from hfix))
  have hle := two_primes_degree g hf (by omega) hx hy hne hP h hcut
    (invariant_divides_det g hf hP hm h he)
  have hm3 : m < 3 := lt_of_not_ge fun h' =>
    hle.not_ge (Nat.mul_le_mul_right _ h')
  have hz : (⇑f) ⁻¹' zeroSet P = zeroSet P := by
    rw [← g.preimage_form hf hP,he]
    ext t
    have hu := ((isUnit_iff_ne_zero.mpr hc).map (base K).spCoord).apply t
    change (¬ IsUnit (PSpace.poly _ t)) ↔ ¬ IsUnit (PSpace.poly P t)
    rw [map_mul,map_pow,PSpace.poly_C,Pi.mul_apply,Pi.pow_apply,IsUnit.mul_iff,
      and_iff_right hu,isUnit_pow_iff (by omega : d ≠ 0)]
  by_cases hm1 : m = 1
  · subst m
    obtain ⟨a,rfl⟩ := exists_linear_row P hP
    have ha : a ≠ 0 := by
      intro ha
      apply h.ne_zero
      simp [linForm,ha]
    obtain ⟨l,hl⟩ := Line.of_combination a ha
    have e : zeroSet (linForm a) = l.carrier := by
      ext z
      change (¬ IsUnit (PSpace.poly (linForm a) z)) ↔ _
      rw [poly_linForm]; exact hl z
    exact Or.inl ⟨l,by rwa [← e]⟩
  have hm2 : m = 2 := by omega
  subst m
  exact Or.inr ⟨g,P,c,hP,h,hc,he,hz⟩

theorem invariant_low_degree (h : InvariantCurve f) :
    ∃ n : ℕ, 0 < n ∧
      ((∃ l : Line K, (⇑(morphismIterate f n)) ⁻¹' l.carrier = l.carrier) ∨
        InvariantConic (morphismIterate f n) (d^n)) := by
  obtain ⟨x,n,hx,hn,hs⟩ := prime_return_of_invariant f h
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  have := (finite_flat_iterate f n).1
  have := iterate_dominant f n
  have hcrit : y ∈ primes (morphismIterate f n) :=
    ⟨hy.1,critical_iterate hdim hf hy.2 hn⟩
  have inj : Function.Injective (fun k : ℕ => (⇑(morphismIterate f n))^[k] y) := by
    have e (k : ℕ) : (⇑(morphismIterate f n))^[k] y = (⇑f)^[n*k] y := by
      rw [← iterate_apply,iterate_mul_hom,iterate_apply]
    exact fun i j hh => Nat.eq_of_mul_eq_mul_left hn (hi ((e i).symm.trans (hh.trans (e j))))
  exact ⟨n,hn,line_or_conic (iterate_over f _ hf n) (one_lt_pow₀ hd hn.ne')
    (polarized_iterate f hp n) hcrit inj hx hs⟩

end DML.ProjectivePlane
