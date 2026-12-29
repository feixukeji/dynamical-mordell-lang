import MovingParameters
import MovingBoundaryPower

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Extension

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem asymmetric_pull {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : space K ⟶ space K) [IsFinite f] [IsDominant f]
    (hf : f ≫ base K = base K)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ 2))
    {p q : space K} (hpq : f p = q) (hqp : f q = p)
    (sp : Sole f p) (sq : Sole f q) (np : ¬ FullAt f p) (nq : ¬ FullAt f q)
    (l m n : Line K) (hpl : p ∈ l.carrier) (hqm : q ∈ m.carrier)
    (hpn : p ∈ n.carrier) (hln : l.carrier ≠ n.carrier)
    (hl : (⇑f) ⁻¹' m.carrier = l.carrier) (hm : (⇑f) ⁻¹' n.carrier = m.carrier)
    {s t : (space K).Raw} (hs : (hyperplane K).Reg s) (ht : (hyperplane K).Reg t)
    (es : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier)
    (et : ∀ z, ¬ IsUnit (t z) ↔ z ∈ n.carrier) :
    ∃ E T H U : (space K).Os p, IsUnit T ∧ IsUnit U ∧
      (morphismIterate f 2).rawMap s p =
        (s p)^2*E + s p*(t p)^2*T + (t p)^4*H ∧
      (morphismIterate f 2).rawMap t p = (s p)^4*U := by
  classical
  have hqc : IsClosed {q} := sq.1
  obtain ⟨r,hqr,hmr⟩ := other_direction hqc m hqm
  obtain ⟨w,hw,ew⟩ := m.equation
  obtain ⟨v,hv,ev⟩ := r.equation
  obtain ⟨a,b,ha,hb,hab⟩ := moving_parameters f hf hp sp np l m n r hl hpl hpn
    (hpq.symm ▸ hqr) hln hmr hs ht hv es et ev
  obtain ⟨c,d,hc,hd,hcd⟩ := moving_parameters f hf hp sq nq m n r l hm hqm hqr
    (hqp.symm ▸ hpl) hmr hln.symm hw hv hs ew ev es
  have hpoww := moving_boundary_power hf (by decide : 1 < 2) hp l m hl sp.1 hs hw es ew
  have hpowt := moving_boundary_power hf (by decide : 1 < 2) hp m n hm sq.1 hw ht ew et
  subst q
  let φ := f.mapOs p
  have hmap {w : (space K).Raw} : φ (w (f p)) = f.rawMap w p := rfl
  have hiter (w : (space K).Raw) :
      (morphismIterate f 2).rawMap w p = φ (f.rawMap w (f p)) := by
    change (f ≫ f ≫ 𝟙 _).rawMap w p = _
    simp only [Category.comp_id, Scheme.Hom.comp_rawMap, RingHom.comp_apply,
      Scheme.Hom.rawMap_apply]
    rfl
  obtain ⟨u,hu⟩ := hpoww.symm
  have hu' : f.rawMap w p = (s p)^2 * (u : (space K).Os p) := hu.symm
  have htwo : IsUnit (2 : (space K).Os p) :=
    (by simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (by norm_num : (2:K) ≠ 0)).map ((base K).spOs p))
  have hU : Associated ((morphismIterate f 2).rawMap t p) ((s p)^4) := by
    have hh := (hpowt.map φ).trans (show Associated (φ ((w (f p))^2))
      ((s p)^4) from ?_)
    · rw [hiter]
      exact hh
    · rw [map_pow, hmap, hu']
      exact ⟨(u^2)⁻¹, by
        rw [mul_pow, mul_assoc]
        change (s p ^ 2)^2 * (↑(u^2) * (↑((u^2)⁻¹) : (space K).Os p)) = _
        rw [← Units.val_mul]
        simp [← pow_mul]⟩
  obtain ⟨U,hU⟩ := hU.symm
  let A := φ c
  let B := φ d
  have hA : IsUnit A := hc.map φ
  have hB : IsUnit B := hd.map φ
  refine ⟨A*b^2 + (u : (space K).Os p)*B, 2*A*a*b, A*a^2, ↑U,
    ((htwo.mul hA).mul ha).mul hb, U.isUnit, ?_, ?_⟩
  · rw [hiter, hcd, map_add, map_mul, map_pow, map_mul, hmap, hmap, hab, hu']
    dsimp [A, B]
    ring
  · exact hU.symm

end DML.ProjectivePlane
