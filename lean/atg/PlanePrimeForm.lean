import PrimePullbackOrder

/-! Write the reduced equation of an arbitrary prime of the plane
as a homogeneous form, preserving the ideal at every stalk. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open DML.Ramification DML.Picard
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

theorem hyperplane_generates (L : (space K).Line) :
    ∃ n : ℤ, ((hyperplane K)^n).Isomorphic L := by
  obtain ⟨B,hB⟩ := cyclic K
  obtain ⟨n,hn⟩ := hB (hyperplane K)
  obtain ⟨m,hm⟩ := hB L
  obtain ⟨l,_⟩ := exists_line_avoiding (genericPoint (space K))
  have := Line.integral_source K
  have := l.closed_immersion
  have he : numClass (hyperplane K) = n • numClass B := by
    rw [numClass_congr (base K) hn.symm,numClass_zpow (base K)]
  have ht := degree_eq_mul (Line.source_dim K) (numClass_restrict l.incl he)
  rw [l.degree_one] at ht
  let a := degree (l.incl.lineMap B)
  refine ⟨a*m,((hn.symm.zpow _).trans ?_)⟩
  rw [← zpow_mul,← mul_assoc,show n*a=1 from ht.symm,one_mul]
  exact hm

theorem prime_class {x : space K} (hx : Order.height x = 1) :
    ∃ m : ℕ, 0 < m ∧ (primeLine x).Isomorphic ((hyperplane K)^m) := by
  obtain ⟨n,hn⟩ := hyperplane_generates (primeLine x)
  obtain ⟨y,hy,hpos⟩ := intersecting_prime (base K) (surface K) (ample K) hx
  have he : numClass (primeLine x) = n • numClass (hyperplane K) := by
    rw [numClass_congr (base K) hn.symm,numClass_zpow (base K)]
  have ht := degree_eq_mul (locus_dim y hy) (numClass_restrict (incl y) he)
  have hm : 0 < n := pos_of_mul_pos_left (hpos.trans_eq ht)
    (weight_pos y (base K) hy (ample K)).le
  refine ⟨n.toNat,by omega,?_⟩
  rw [← zpow_natCast,Int.toNat_of_nonneg hm.le]
  exact hn.symm

theorem prime_form {x : space K} (hx : Order.height x = 1) :
    ∃ (m : ℕ) (P : Form K), 0 < m ∧ P.IsHomogeneous m ∧ P ≠ 0 ∧
      ∀ z : space K, Ideal.span {PSpace.poly P z} = (incl x).ker.stalk z := by
  have sm := rank_two (base K) (surface K)
  have hcut := cuts_cartier (prime_cartier sm x hx)
  obtain ⟨m,hm,w,hw⟩ := prime_class hx
  have hr : (hyperplane K ^ m).Reg ((show (space K).Raw from w.val) * primeEquation x) := by
    rw [← hw,LineBundle.reg_principal_mul]
    exact hcut.reg
  have := IsProjective.isProper (base K)
  have := QuasiCompact.compactSpace_of_compactSpace (base K)
  obtain ⟨p,_,hp⟩ := isClosed_univ.exists_closed_singleton (univ_nonempty (α := space K))
  obtain ⟨u,hu⟩ := Axes.exists_centered p hp
  obtain ⟨P,hP,he⟩ := section_form hu m _ hr
  refine ⟨m,P,hm,hP,?_,?_⟩
  · intro h
    rw [h,map_zero] at he
    exact prime_equation_ne sm hx x
      ((w.isUnit.apply x).mul_left_cancel (by rw [mul_zero]; exact (congrFun he x).symm))
  intro z
  rw [he,Pi.mul_apply,hcut.stalk z,Ideal.span_singleton_eq_span_singleton]
  exact Associated.symm ⟨(w.isUnit.apply z).unit,mul_comm _ _⟩

end DML.ProjectivePlane
