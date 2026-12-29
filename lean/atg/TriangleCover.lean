import NoTripleCross
import SingleLineExists
import ThreeFibres
import TransverseLinear

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

set_option backward.isDefEq.respectTransparency false in
private theorem single_three {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (l : Line K) (hl : SingleLine f l) {a b c : space K}
    (ha : Sole f a) (hb : Sole f b) (hc : Sole f c)
    (hal : a ∈ l.carrier) (hbl : b ∈ l.carrier) (hcl : c ∈ l.carrier) :
    a = b ∨ a = c ∨ b = c := by
  obtain ⟨m,hm⟩ := hl
  have hr : f '' l.carrier ⊆ m.carrier := by
    rintro _ ⟨x,hx,rfl⟩
    exact hm.ge hx
  exact line_three_fibres hf (by decide : 1 < (2:ℕ)) hp l m hr
    ha.1 hb.1 hc.1 hal hbl hcl ha.2 hb.2 hc.2

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem triangle_cover {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {f : space K ⟶ space K} [IsFinite f] [IsDominant f] (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    (l m : Line K) (hl : SingleLine f l) (hm : SingleLine f m) (hne : l.carrier ≠ m.carrier)
    {p q w : space K} (hp0 : p ∈ exceptionalPoints f) (hq0 : q ∈ exceptionalPoints f)
    (hnp : ¬ FullAt f p) (hnq : ¬ FullAt f q)
    (hpl : p ∈ l.carrier) (hqm : q ∈ m.carrier)
    (hw : IsClosed {w}) (hwl : w ∈ l.carrier) (hwm : w ∈ m.carrier) :
    exceptionalPoints f ⊆ {p,q,w} := by
  classical
  have sp := sole_of_exceptional hp0
  have sq := sole_of_exceptional hq0
  have sw := single_intersection hl hm hne hw hwl hwm
  have fw := single_cross_full hf hp hl hm hne hw hwl hwm
  have hpw : p ≠ w := fun h => hnp (h ▸ fw)
  have hqw : q ≠ w := fun h => hnq (h ▸ fw)
  intro x hx
  have sx := sole_of_exceptional hx
  by_cases hxp : x = p
  · simp [hxp]
  by_cases hxq : x = q
  · simp [hxq]
  by_cases hxw : x = w
  · simp [hxw]
  exfalso
  have hxl : x ∉ l.carrier := by
    intro h
    rcases single_three hf hp l hl sp sw sx hpl hwl h with h' | h' | h'
    · exact hpw h'
    · exact hxp h'.symm
    · exact hxw h'.symm
  have hxm : x ∉ m.carrier := by
    intro h
    rcases single_three hf hp m hm sq sw sx hqm hwm h with h' | h' | h'
    · exact hqw h'
    · exact hxq h'.symm
    · exact hxw h'.symm
  by_cases hfull : FullAt f x
  · obtain ⟨n,hnx,hnp'⟩ := Line.through sx.1 sp.1 hxp
    have sn := hfull.join hp sx sp hxp hnx hnp'
    have he := single_line_unique hf hp sp hnp n l hnp' hpl sn hl
    exact hxl (he.le hnx)
  obtain ⟨n,hn,hxn⟩ := single_line_exists hf hp hx hfull
  have hln : l.carrier ≠ n.carrier := fun e => hxl (e.symm ▸ hxn)
  have hmn : m.carrier ≠ n.carrier := fun e => hxm (e.symm ▸ hxn)
  obtain ⟨v,⟨hv,hvl,hvn⟩,_⟩ := lines_intersect l n hln
  have sv := single_intersection hl hn hln hv hvl hvn
  have fv := single_cross_full hf hp hl hn hln hv hvl hvn
  have hpv : p ≠ v := fun e => hnp (e ▸ fv)
  have hwv : w ≠ v := by
    intro e
    exact no_triple_cross hf hp hl hm hn hne hln hmn hw hwl hwm (e.symm ▸ hvn)
  rcases single_three hf hp l hl sp sw sv hpl hwl hvl with h | h | h
  · exact hpw h
  · exact hpv h
  · exact hwv h

end DML.ProjectivePlane
