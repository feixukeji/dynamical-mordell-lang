import PrimePowerIdentity
import PrimeDegreeBound

/-! A critical prime appears with multiplicity at least two in
the polynomial pullback of its reduced image equation. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set MvPolynomial DML.Eigen IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]


theorem prime_form_dvd {x : space K} (hx : Order.height x = 1)
    {m : ℕ} {P : Form K} (hm : 0 < m) (hp : P.IsHomogeneous m) (h : Prime P)
    (hcut : ∀ z, Ideal.span {PSpace.poly P z} = (incl x).ker.stalk z)
    {n : ℕ} {Q : Form K} (hq : Q.IsHomogeneous n) (hQ : Q ≠ 0)
    (hu : ¬ IsUnit (PSpace.poly Q x)) : P ∣ Q := by
  by_contra hn
  have hfin := common_plane_finite P Q hp hq h.ne_zero hQ
    (h.irreducible.isRelPrime_iff_not_dvd.mpr hn)
  apply zeroSet_infinite hm P hp h.ne_zero
  apply hfin.subset
  intro z hz
  refine ⟨hz,?_⟩
  have hmz : z ∈ closure {x} := by
    by_contra he
    have ht := (prime_equation_unit (rank_two (base K) (surface K)) hx z).mpr he
    apply hz
    rw [← Ideal.span_singleton_eq_top,hcut,
      (cuts_cartier (prime_cartier (rank_two (base K) (surface K)) x hx)).stalk]
    exact Ideal.span_singleton_eq_top.mpr ht
  intro hunit
  have hh := (section_mem_P hmz (PSpace.reg_poly hq)).mpr hu
  exact (P_isPrime x z hmz).ne_top (Ideal.eq_top_of_isUnit_mem _ hh hunit)

theorem critical_square_factor {f : space K ⟶ space K} [IsDominant f] [IsFinite f]
    (hf : f ≫ base K = base K) {d : ℕ} (hd : 0 < d) (g : PlaneForms f d)
    {x : space K} (hx : x ∈ primes f)
    {m : ℕ} {P : Form K} (hm : 0 < m) (hp : P.IsHomogeneous m) (h : Prime P)
    (hcut : ∀ z, Ideal.span {PSpace.poly P z} = (incl x).ker.stalk z)
    {n : ℕ} {Q : Form K} (hq : Q.IsHomogeneous n) (hQ : Q ≠ 0)
    (hcut' : ∀ z, Ideal.span {PSpace.poly Q z} = (incl (f x)).ker.stalk z) :
    P^2 ∣ g.subst Q := by
  have hne : g.subst Q ≠ 0 :=
    fun e => hQ (subst_injective f hf g hd (e.trans (map_zero _).symm))
  have he : Ideal.span {PSpace.poly (g.subst Q) x} = DML.Extension.fibreIdeal f x := by
    rw [DML.Extension.fibreIdeal,← stalk_at_prime,← hcut',Ideal.map_span,image_singleton,
      g.pull hf hq,Pi.mul_apply,Ideal.span_singleton_eq_span_singleton]
    exact Associated.symm ⟨((g.unit.isUnit.pow n).apply x).unit,mul_comm _ _⟩
  have hu : ¬ IsUnit (PSpace.poly (g.subst Q) x) := by
    rw [← Ideal.span_singleton_eq_top,he]
    exact (map_maximalIdeal_lt_top (f.mapOs x)).ne
  obtain ⟨A,hA⟩ := prime_form_dvd hx.1 hm hp h hcut (g.subst_degree hq) hne hu
  have hn : ¬ IsUnit (PSpace.poly A x) := by
    intro ht
    apply DML.Extension.map_maximalIdeal_ne_of_not_etale (base K) (surface K) f hf x hx.2
    change DML.Extension.fibreIdeal f x = _
    rw [← he,hA,map_mul,Pi.mul_apply,← stalk_at_prime,← hcut,
      Ideal.span_singleton_eq_span_singleton]
    exact Associated.symm ⟨ht.unit,rfl⟩
  have hdvd := prime_form_dvd hx.1 hm hp h hcut
    (homogeneous_factors (g.subst_degree hq) hne hA).2 (right_ne_zero_of_mul (hA.symm.trans_ne hne)) hn
  rw [hA,pow_two]
  exact mul_dvd_mul_left _ hdvd

end DML.ProjectivePlane
