import AsymmetricPull
import AsymmetricRange
import SlowAttraction

/-! A return with exactly one aligned pair of directions has order
at most 15^n after 4n iterates. This excludes growth rate 2. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
variable {f : space K ⟶ space K} {d : ℕ} {l : Line K} {p : space K}
open DML.Extension Function
variable [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))

include hf hp

theorem asymmetric_excluded {q : space K} (hpq : f p = q) (hqp : f q = p)
    (hp0 : p ∈ maximalCycles f 2) (sq : Sole f q)
    (np : ¬ FullAt f p) (nq : ¬ FullAt f q)
    (l m n : Line K) (hpl : p ∈ l.carrier) (hqm : q ∈ m.carrier)
    (hln : l.carrier ≠ n.carrier)
    (hl : (⇑f) ⁻¹' m.carrier = l.carrier) (hm : (⇑f) ⁻¹' n.carrier = m.carrier) :
    False := by
  have sp := sole_of_exceptional (maximal_subset f 2 hp0)
  have hpn : p ∈ n.carrier := hqp ▸ (show f q ∈ n.carrier from hm.ge hqm)
  obtain ⟨s,hs,es⟩ := l.equation
  obtain ⟨t,ht,et⟩ := n.equation
  obtain ⟨E,T,H,U,hT,hU,hE,hY⟩ := asymmetric_pull f hf hp hpq hqp sp sq np nq l m n hpl hqm
    hpn hln hl hm hs ht es et
  let g := morphismIterate f 2
  have hg : g p = p := (iterate_apply f 2 p).trans (show f (f p) = p by rw [hpq,hqp])
  let F := germ g p hg
  have hx : F (s p) = (s p)^2*E + s p*(t p)^2*T + (t p)^4*H :=
    (germ_on_raw g hg s).trans hE
  have hy : F (t p) = (s p)^4*U := (germ_on_raw g hg t).trans hY
  have hpair := line_pair_germs l n hln sp.1 hpl hpn hs ht es et
  obtain ⟨hs',hne,_⟩ := transverse_change sp.1 l n n hln hln hpl hpn hpn
    hs hs ht ht es es et et
  have ht' := ray_prime sp.1 (show RayAt p t from ⟨ht,n,hpn,et⟩)
  have hs1 : ExactOrder (s p) 1 := ⟨by rw [pow_one]; exact mem_nonunits_iff.mpr hs'.not_isUnit,
    section_not_square n l hln.symm sp.1 hpn hpl hs es⟩
  have ht1 : ExactOrder (t p) 1 := ⟨by rw [pow_one]; exact mem_nonunits_iff.mpr ht'.not_isUnit,
    section_not_square l n hln sp.1 hpl hpn ht et⟩
  have := (base K).isRegularLocalRing p
  have : IsDomain ((space K).Os p) := IsRegularLocalRing.isDomain _
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  have hr := polarized_rank (base K) (surface K) f hf (ample K) (by decide : 1 < 2) hp
  apply slow_attraction_stride (base K) (surface K) f hf (by decide : 1 < 2)
    (by decide : 0 < 15) (by decide : 0 < 4) (by decide) hr hp0
  intro i hi
  have hb : localIdeal g p (2*i) ≤ maximalIdeal ((space K).Os p)^(15^i+1) := by
    change fibreIdeal (morphismIterate (morphismIterate f 2) (2*i)) p ≤ _
    rw [iterate_mul_hom,show 2*(2*i)=4*i by omega]
    exact hi
  exact asymmetric_loss (plane_embedding_dim sp.1) F hs' ht' hne hpair hT hU hx hy hs1 ht1 i
    ((iterate_germ_mem_iff g p hg _ _).mpr hb (s p) (mem_nonunits_iff.mpr hs'.not_isUnit))

end DML.ProjectivePlane
