import LineChainObstruction
import SectionObstruction
import LineIdealBound
import SmallFibreSection

/-! Every persistent centre has maximal local degree. If its local
degree were smaller, the iterated fibre ideal would have a short
nonzero section. The intersection estimate forbids such a section. -/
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

include hf hd hp hl

theorem centre_full_degree (c : NormalizedChain (base K) f)
    (ho : ∀ i, c.x i ∉ l.carrier) (hm : c.MarkedLow l.carrier)
    {p : space K} (hc : IsClosed {p}) (hf' : f p = p)
    (hpt : ∀ i, p ∈ c.centres l.carrier i) :
    localLength f p = (d:ℕ∞)^2 ∧ (⇑f) ⁻¹' {p} = {p} := by
  have hdim := rank_two (base K) (surface K)
  have : Flat f := f.flat_of_smooth_lqf (base K) (base K) (fun z => by rw [hdim.rdim,hdim.rdim])
  obtain ⟨s,u,hs,he,hu⟩ := line_pull_power hf hd hp l hl
  obtain ⟨M,_,hM⟩ := c.point_order_growth hf (ample K) (by omega) hp l.closed hl hm ho hs he hu
    (fun x hx hcl => line_ideal_bound hf hp l hl hs he x hcl hx)
  have hge : (d:ℕ∞)^2 ≤ localLength f p := by
    by_contra! hlt
    obtain ⟨k,b,t,hb,ht,hn,hmem⟩ := small_fibre_section f hc hf' hlt M
    exact hb.not_ge (c.section_degree_lower (surface K) hf (ample K) hp l.closed hl hm ho hM
      hpt ht hn hmem)
  obtain ⟨hle,hstrict⟩ := length_degree (base K) f p (by rwa [hf'])
  have hdeg : (coverDegree f : ℕ∞) ≤ (d:ℕ∞)^2 := by
    exact_mod_cast polarized_rank (base K) (surface K) f hf (ample K) hd hp
  refine ⟨le_antisymm (hle.trans hdeg) hge,Subset.antisymm ?_ (singleton_subset_iff.mpr hf')⟩
  intro z hz
  by_contra hn
  have hh := (hstrict z ((show f z = p from hz).trans hf'.symm) hn).trans hdeg
  have hlt : localLength f p < (d:ℕ∞)^2 :=
    (ENat.add_one_le_iff (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)).mp hh
  exact hlt.not_ge hge

theorem line_chain_singletons (h : LineChain f l d) :
    ∃ c : NormalizedChain (base K) f, (∀ i, c.x i ∉ l.carrier) ∧
      c.MarkedLow l.carrier ∧ Tendsto (c.deg (hyperplane K)) atTop atTop ∧
      (c.centres l.carrier 0).Nonempty ∧
      (∀ i, c.centres l.carrier i = c.centres l.carrier 0) ∧
      ∀ z ∈ c.centres l.carrier 0, IsClosed {z} ∧ f z = z ∧
        localLength f z = (d:ℕ∞)^2 ∧ (⇑f) ⁻¹' {z} = {z} := by
  obtain ⟨c,ho,hm,hg,hn,he,hfix,_⟩ := h
  refine ⟨c,ho,hm,hg,hn,he,fun z hz => ?_⟩
  obtain ⟨hc,hf',_⟩ := hfix z hz
  exact ⟨hc,hf',centre_full_degree hf hd hp l hl c ho hm hc hf' (fun i => (he i).ge hz)⟩

theorem LineChain.exceptional (h : LineChain f l d) :
    ∃ z ∈ l.carrier, IsClosed {z} ∧ f z = z ∧ (⇑f) ⁻¹' {z} = {z} := by
  obtain ⟨c,_,_,_,⟨z,hz⟩,_,he⟩ := line_chain_singletons hf hd hp l hl h
  obtain ⟨hc,he',_,hs⟩ := he z hz
  obtain ⟨p,hp',rfl⟩ := hz
  exact ⟨_,hp',hc,he',hs⟩

end DML.ProjectivePlane
