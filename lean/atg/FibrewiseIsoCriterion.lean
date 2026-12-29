import FibrationFibres

noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem injective_of_fibrewise_iso {X Y B : Scheme.{0}}
    (p : X ⟶ B) (q : Y ⟶ B) (r : X ⟶ Y) (hr : r ≫ q = p)
    (h : ∀ b : B, IsIso (overFibreMap p q r hr (B.fromSpecResidueField b))) :
    Function.Injective r := by
  classical
  intro a b hab
  have hpab : p a = p b := by
    rw [← hr]
    exact congrArg q hab
  let i := B.fromSpecResidueField (p a)
  let u := overFibreMap p q r hr i
  have : IsIso u := h (p a)
  obtain ⟨a',ha'⟩ : ∃ a' : (pullback p i : Scheme), pullback.fst p i a' = a := by
    change a ∈ range (⇑(p.fiberι (p a)))
    rw [p.range_fiberι]
    rfl
  obtain ⟨b',hb'⟩ : ∃ b' : (pullback p i : Scheme), pullback.fst p i b' = b := by
    change b ∈ range (⇑(p.fiberι (p a)))
    rw [p.range_fiberι]
    exact hpab.symm
  have he : u a' = u b' := by
    apply (q.fiberι (p a)).isEmbedding.injective
    change (pullback.fst q i) (u a') = (pullback.fst q i) (u b')
    have hu : u ≫ pullback.fst q i = pullback.fst p i ≫ r := overFibreMap_fst ..
    have ha'' : (pullback.fst q i) (u a') = r a := by
      rw [← Scheme.Hom.comp_apply, hu, Scheme.Hom.comp_apply, ha']
    have hb'' : (pullback.fst q i) (u b') = r b := by
      rw [← Scheme.Hom.comp_apply, hu, Scheme.Hom.comp_apply, hb']
    exact ha''.trans (hab.trans hb''.symm)
  exact ha'.symm.trans ((congrArg (pullback.fst p i) (u.isEmbedding.injective he)).trans hb')

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
theorem iso_of_fibrewise_iso {K : Type} [Field K] {X Y B : Scheme.{0}}
    (π : X ⟶ Sp K) [Smooth π] (τ : Y ⟶ Sp K) [Smooth τ]
    (p : X ⟶ B) (q : Y ⟶ B) (r : X ⟶ Y) [IsProper r] (hr : r ≫ q = p)
    (hd : ∀ x : X, τ.rdim (r x) ≤ π.rdim x)
    (h : ∀ b : B, IsIso (overFibreMap p q r hr (B.fromSpecResidueField b))) :
    IsIso r := by
  classical
  have hinj := injective_of_fibrewise_iso p q r hr h
  have : LocallyQuasiFinite r := .of_finite_preimage_singleton r
    (fun y => (Set.subsingleton_singleton.preimage hinj).finite)
  have : IsFinite r := IsFinite.of_isProper_of_locallyQuasiFinite r
  have : Flat r := r.flat_of_smooth_lqf π τ hd
  apply (Scheme.Hom.isIso_iff_finrank_eq r).mpr
  funext y
  let i := B.fromSpecResidueField (q y)
  let u := overFibreMap p q r hr i
  have : IsIso u := h (q y)
  obtain ⟨y',hy'⟩ : ∃ y' : (pullback q i : Scheme), pullback.fst q i y' = y := by
    change y ∈ range (⇑(q.fiberι (q y)))
    rw [q.range_fiberι]
    rfl
  have hh := Scheme.Hom.finrank_of_isPullback (pullback.fst p i) u r (pullback.fst q i)
    (overFibreMap_square p q r hr i) y'
  rw [u.finrank_eq_one_of_isIso, Pi.one_apply, hy'] at hh
  exact hh.symm

end DML.Ramification
