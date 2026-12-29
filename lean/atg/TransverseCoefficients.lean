import ResidueCycle

noncomputable section
namespace DML.ProjectivePlane
open Function IsLocalRing

variable {R K : Type} [CommRing R] [IsDomain R] [Field K]

omit [IsDomain R] in
private theorem error_power (σ : R →+* K) (s t x b : R) (ht : σ t = 0) (hx : σ x = 0)
    (h : x = t + b*s) {d : ℕ} (hd : 1 < d) :
    ∃ e, x^d = t^d + s*e ∧ σ e = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d from hd)
  induction n with
  | zero =>
    refine ⟨b*(x+t),?_,by simp [hx,ht]⟩
    rw [h]; ring
  | succ n ih =>
    obtain ⟨e,he,_⟩ := ih (by omega)
    refine ⟨t^(2+n)*b + e*x,?_,by simp [hx,ht,zero_pow (by omega : 2+n ≠ 0)]⟩
    rw [← Nat.add_assoc,pow_succ,pow_succ,he,h]
    ring

theorem transverse_coefficients (F : R →+* R) (σ : R →+* K) (hr : ∀ x, σ (F x) = σ x)
    {s t x y a b u a' b' u' L A B : R} {d : ℕ} (hd : 1 < d)
    (hs : Prime s) (hnt : ¬ s ∣ t) (hs0 : σ s = 0) (ht0 : σ t = 0)
    (hx : x = L*s) (hy : y = A*t+B*s)
    (hp : F s = u*s^d) (hp' : F x = u'*x^d)
    (hq : F t = a*t^d+s*b) (hq' : F y = a'*y^d+x*b') :
    σ u'*(σ L)^d = σ L*σ u ∧ σ a'*(σ A)^d = σ A*σ a ∧ σ L*σ b' = σ A*σ b := by
  have eqU : u'*L^d = F L*u := by
    apply mul_right_cancel₀ (pow_ne_zero d hs.ne_zero)
    rw [mul_assoc,← mul_pow,← hx,← hp',mul_assoc,← hp,← map_mul,hx]
  obtain ⟨e,he,he0⟩ := error_power σ s (A*t) y B (by simp [ht0]) (by simp [hy,ht0,hs0]) hy hd
  rw [mul_pow] at he
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d from hd)
  have hd' : s^d = s*s^(n+1) := by rw [← pow_succ',hn,show 2+n=n+1+1 by omega]
  have hdiff : (a'*A^d-F A*a)*t^d =
      s * (F A*b+F B*u*s^(n+1)-a'*e-L*b') := by
    rw [hy,map_add,map_mul,map_mul,hq,hp,hd'] at hq'
    rw [hy] at he
    rw [he,hx] at hq'
    linear_combination -hq'
  have hdiv : s ∣ (a'*A^d-F A*a) :=
    (hs.dvd_or_dvd (show s ∣ (a'*A^d-F A*a)*t^d from ⟨_,hdiff⟩)).resolve_right
      (fun h => hnt (hs.dvd_of_dvd_pow h))
  obtain ⟨j,hj⟩ := hdiv
  rw [hj,mul_assoc] at hdiff
  have hb := congrArg σ (mul_left_cancel₀ hs.ne_zero hdiff)
  have ha := congrArg σ hj
  have hu := congrArg σ eqU
  simp only [map_add,map_sub,map_mul,map_pow,hr,ht0,hs0,he0,zero_pow (by omega : d ≠ 0),
    zero_pow (by omega : n+1 ≠ 0),mul_zero,zero_mul,add_zero,sub_zero] at ha hb hu
  exact ⟨hu,sub_eq_zero.mp ha,(sub_eq_zero.mp hb.symm).symm⟩

end DML.ProjectivePlane
