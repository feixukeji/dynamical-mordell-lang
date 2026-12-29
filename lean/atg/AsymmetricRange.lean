import CubicRange
import CubicOrigin

/-! Quantitative loss along a two-cycle with just one aligned
passage. The first cubic term cannot disappear. Thereafter exact
orders place the pair in a range where no leading terms tie. -/
noncomputable section
namespace DML.Ramification
open Function IsLocalRing

variable {R : Type} [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (hd : embeddingDim R = 2)
    {x y E T H U : R} (F : R →+* R)
    (hx : Prime x) (hy : Prime y) (hne : ¬ x ∣ y)
    (hm : maximalIdeal R = Ideal.span {x} ⊔ Ideal.span {y})
    (ht : IsUnit T) (hu : IsUnit U)
    (hF : F x = x^2*E + x*y^2*T + y^4*H)
    (hG : F y = x^4*U)

private def InRange (G : R →+* R) (x y E : R) (n : ℕ) : Prop :=
  0 < n ∧ ExactOrder (G x) n ∧ ∃ m : ℕ, ExactOrder (G y) m ∧ n < m ∧
    (IsUnit E ∨ 3*m ≤ 4*n)

omit hd [IsDomain R] in
private theorem high_or_unit (G : R →+* R) {n m : ℕ} (h : n ≤ m)
    (hx' : ExactOrder (G x) n) (hy' : ExactOrder (G y) m)
    (he : maximalIdeal R = Ideal.span {x} ⊔ Ideal.span {y}) (a : R) :
    IsUnit (G a) ∨ G a ∈ maximalIdeal R^n := by
  by_cases hh : IsUnit a
  · exact Or.inl (hh.map G)
  have hmem := Ideal.mem_map_of_mem G (show a ∈ maximalIdeal R from mem_nonunits_iff.mpr hh)
  rw [he,Ideal.map_sup,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton] at hmem
  have hle : Ideal.span {G x} ⊔ Ideal.span {G y} ≤ maximalIdeal R^n :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hx'.1)
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_le_pow_right h hy'.1))
  exact Or.inr (hle hmem)

include hd hm ht hu hF hG in
private theorem in_range_step (G : R →+* R) {n : ℕ} (h : InRange G x y E n) :
    ∃ k, InRange (G.comp F) x y E k ∧ 3*k ≤ 11*n := by
  obtain ⟨hn,ha,m,hb,hlt,hbnd⟩ := h
  have hny : ExactOrder ((G.comp F) y) (n*4) := by
    rw [RingHom.comp_apply,hG,map_mul,map_pow]
    exact (ha.pow hd 4).mul_unit (hu.map G)
  have eq : (G.comp F) x = G x^2*G E + G x*G y^2*G T + G y^4*G H := by
    rw [RingHom.comp_apply,hF]
    simp only [map_mul,map_add,map_pow]
  by_cases hE : IsUnit E
  · refine ⟨n*2,⟨by omega,?_,n*4,hny,by omega,Or.inl hE⟩,by omega⟩
    rw [eq]
    exact unit_quadratic_order hd ha (Ideal.pow_le_pow_right hlt.le hb.1) hn (hE.map G) _ _
  have he : E ∈ maximalIdeal R := mem_nonunits_iff.mpr hE
  rw [hm] at he
  obtain ⟨u,hu',v,hv',he⟩ := Submodule.mem_sup.mp he
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hu'
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hv'
  have hsplit := high_or_unit G hlt.le ha hb hm
  obtain ⟨k,hk,hk',hord⟩ := cubic_order_range hd ha hb hn hlt (hbnd.resolve_left hE)
    (hsplit a) (hsplit b) (ht.map G) (G H)
  refine ⟨k,⟨by omega,?_,n*4,hny,by omega,Or.inr (by omega)⟩,hk'⟩
  rw [eq,← he,map_add,map_mul,map_mul]
  exact hord

include hd hx hy hne hm ht hu hF hG

private theorem in_range_start (h : ExactOrder x 1) (h' : ExactOrder y 1) :
    ∃ n, InRange F x y E n ∧ 3*n ≤ 11 := by
  have hny : ExactOrder (F y) 4 := by
    rw [hG]
    exact (h.pow hd 4).mul_unit hu
  by_cases hE : IsUnit E
  · refine ⟨2,⟨by decide,?_,4,hny,by decide,Or.inl hE⟩,by decide⟩
    rw [hF]
    exact unit_quadratic_order hd h h'.1 Nat.one_pos hE _ _
  have he : E ∈ maximalIdeal R := mem_nonunits_iff.mpr hE
  refine ⟨3,⟨by decide,?_,4,hny,by decide,Or.inr (by decide)⟩,by decide⟩
  rw [hF]
  refine ⟨?_,cubic_origin hx hy hne hm he ht⟩
  have he' : E ∈ maximalIdeal R^1 := by simpa
  exact add_mem (add_mem (powers_product (powers_raise h.1 2) he')
      (Ideal.mul_mem_right T _ (powers_product h.1 (powers_raise h'.1 2))))
    (Ideal.pow_le_pow_right (by decide : 3 ≤ 1*4) (Ideal.mul_mem_right H _ (powers_raise h'.1 4)))

theorem asymmetric_loss (h : ExactOrder x 1) (h' : ExactOrder y 1) (i : ℕ) :
    (⇑F)^[2*i] x ∉ maximalIdeal R^(15^i+1) := by
  have aux (k : ℕ) :
      ∃ (G : R →+* R) (n : ℕ), ⇑G = (⇑F)^[2*(k+1)] ∧
        InRange G x y E n ∧ n ≤ 15^(k+1) := by
    induction k with
    | zero =>
      obtain ⟨n,hn,hn'⟩ := in_range_start hd F hx hy hne hm ht hu hF hG h h'
      obtain ⟨k,hk,hk'⟩ := in_range_step hd F hm ht hu hF hG F hn
      exact ⟨F.comp F,k,rfl,hk,by norm_num; omega⟩
    | succ k ih =>
      obtain ⟨G,n,he,hn,hn'⟩ := ih
      obtain ⟨a,ha,ha'⟩ := in_range_step hd F hm ht hu hF hG G hn
      obtain ⟨b,hb,hb'⟩ := in_range_step hd F hm ht hu hF hG (G.comp F) ha
      refine ⟨(G.comp F).comp F,b,?_,hb,by rw [pow_succ _ (k+1)]; omega⟩
      funext z
      rw [Nat.mul_succ,iterate_add_apply,← he]
      rfl
  cases i with
  | zero => exact h.2
  | succ i =>
    obtain ⟨G,n,he,hn,hn'⟩ := aux i
    rw [← he]
    exact fun hmem => hn.2.1.2 (Ideal.pow_le_pow_right (Nat.succ_le_succ hn') hmem)

end DML.Ramification
