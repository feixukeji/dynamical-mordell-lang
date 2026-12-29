import SegreCover
import SegreObstruction
import PlaneThreeCases

/-! There is no totally invariant prime conic. This uses only
the homogeneous pullback equation and absence of base points. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

theorem no_conic_power {P : Form K} (hp : P.IsHomogeneous 2) (h : Prime P)
    {d : ℕ} (hd : 1 < d) (F : Fin 3 → Form K) (hh : ∀ i, (F i).IsHomogeneous d)
    (hb : ∀ v : Triple K, v ≠ 0 → (fun i => eval v (F i)) ≠ 0)
    {c : K} (hc : c ≠ 0) (he : aeval F P = C c * P^d) : False := by
  obtain ⟨A,B,U,V,hA,hB,hU,hV,he',hn,hδ⟩ := Segre.conic_cover hp h F hh hb hc he
  exact Segre.no_cover hd A B U V hA hB hU hV he' hn hδ

theorem no_invariant_conic (f : space K ⟶ space K) {d : ℕ} (hd : 1 < d) :
    ¬ InvariantConic f d := by
  rintro ⟨g,P,c,hp,h,hc,he,_⟩
  exact no_conic_power hp h hd g.F g.homogeneous (forms_base_free g) hc he

variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hf : f ≫ base K = base K) (hd : 1 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    {y : space K} (hy : y ∈ primes f) (hi : Function.Injective (fun n : ℕ => (⇑f)^[n] y))
include hf hd hp hy hi

theorem invariant_iff_return_line : InvariantCurve f ↔
    ∃ (n : ℕ) (l : Line K), 0 < n ∧ (⇑(morphismIterate f n)) ⁻¹' l.carrier = l.carrier := by
  constructor
  · intro h
    obtain ⟨n,hn,hh⟩ := invariant_low_degree hf hd hp hy hi h
    obtain ⟨l,hl⟩ := hh.resolve_right (no_invariant_conic _ (one_lt_pow₀ hd hn.ne'))
    exact ⟨n,l,hn,hl⟩
  rintro ⟨n,l,hn,hl⟩
  exact invariantCurve_of_iterate_line f n hn l hl

theorem invariant_prime_linear {x : space K} (hx : Order.height x = 1)
    (hs : (⇑f) ⁻¹' {x} = {x}) (g : PlaneForms f d) :
    ∃ (a : Triple K) (c : K), a ≠ 0 ∧ c ≠ 0 ∧ g.subst (linForm a) = C c * (linForm a)^d ∧
      ∀ z : space K, Ideal.span {PSpace.poly (linForm a) z} = (incl x).ker.stalk z := by
  obtain ⟨m,P,c,hm,hP,h,hc,hcut,he⟩ := prime_power_identity hf (by omega) hp hx hs g
  have hne : y ≠ x := by
    intro e
    have hfix : f y = y := e.symm ▸ (show f x = x from hs.ge (mem_singleton _))
    exact (by decide : (1:ℕ) ≠ 0) (hi (show (⇑f)^[1] y = (⇑f)^[0] y from hfix))
  have hle := two_primes_degree g hf (by omega) hx hy hne hP h hcut
    (invariant_divides_det g hf hP hm h he)
  have hm3 : m < 3 := lt_of_not_ge fun h' => hle.not_ge (Nat.mul_le_mul_right _ h')
  have hm2 : m ≠ 2 := by
    intro hm2
    subst m
    exact no_conic_power hP h hd g.F g.homogeneous (forms_base_free g) hc he
  obtain rfl : m = 1 := by omega
  obtain ⟨a,rfl⟩ := exists_linear_row P hP
  refine ⟨a,c,?_,hc,he,hcut⟩
  intro ha
  apply h.ne_zero
  simp [linForm,ha]

end DML.ProjectivePlane
