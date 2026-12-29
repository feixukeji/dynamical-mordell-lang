module

public import CurveDetection

/-! The closure of a nonclosed point which is eventually contracted
on an integral surface defines a numerical test. Distinct times of
first contraction give a triangular system on the pullbacks of an
ample bundle. -/
@[expose] public noncomputable section
namespace DML.Numeric
open AlgebraicGeometry CategoryTheory Set TopologicalSpace Function Order
open AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]

theorem point_test [AlgebraicGeometry.IsNoetherian X] (hd : topologicalKrullDim X ≤ 2)
    (x : X) (hc : ¬ IsClosed {x}) (hg : x ≠ genericPoint X) :
    ∃ t : Test X, range t.i = closure {x} := by
  let Z : Closeds X := ⟨closure {x},isClosed_closure⟩
  let V : IrreducibleCloseds X :=
    ⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩
  let T : IrreducibleCloseds X := ⟨univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩
  have upper : height V ≤ 1 := by
    by_contra! h
    have eq := maximal_surface hd (Z := V) (T := T)
      ((ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤)).mpr h) (subset_univ _)
    exact hg (IsGenericPoint.eq
      (show IsGenericPoint x univ from congrArg (fun A : IrreducibleCloseds X => (A : Set X)) eq)
      (genericPoint_spec X))
  let C := (vanishingIdeal Z).subscheme
  let j : C ⟶ X := (vanishingIdeal Z).subschemeι
  have hr : range j = closure {x} := (range_subschemeι _).trans (coe_support_vanishingIdeal Z)
  have hi : AlgebraicGeometry.IsIntegral C := integral_support Z V.isIrreducible
  have hj : IsClosedImmersion j := inferInstance
  refine ⟨⟨C,hi,le_antisymm ((dimension_upper j V hr).trans (WithBot.coe_le_coe.mpr upper)) ?_,
    j,hj⟩,hr⟩
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace j
  obtain ⟨y,_,hy⟩ := isClosed_univ.exists_closed_singleton (univ_nonempty (α := C))
  let P : IrreducibleCloseds C := ⟨{y},isIrreducible_singleton,hy⟩
  let Q : IrreducibleCloseds C := ⟨univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩
  have lt : P < Q := lt_of_le_not_ge (show P ≤ Q from subset_univ _) (by
    intro h
    obtain ⟨z,hz⟩ := hr.ge (show x ∈ closure {x} from subset_closure rfl)
    have he : z = y := h (show z ∈ Q from trivial)
    have cl := j.isClosedMap _ hy
    rw [image_singleton,← he,hz] at cl
    exact hc cl)
  exact le_trans (show (1 : WithBot ℕ∞) ≤ ↑(height Q) from WithBot.coe_le_coe.mpr
    ((le_add_self : 1 ≤ height P + 1).trans (height_add_one_le lt))) (height_le_krullDim Q)

variable {k : Type} [Field k] [IsAlgClosed k]
    (π : X ⟶ Sp k) [IsProjective π] (f : X ⟶ X)

omit [AlgebraicGeometry.IsIntegral X] in
theorem eval_pull (H : X.Line) (t : Test X) (n : ℕ) :
    (numClass ((morphismIterate f n).lineMap H)).val t =
      (degree ((t.i ≫ morphismIterate f n).lineMap H) : ℝ) := by
  rw [Scheme.Hom.comp_lineMap]
  rfl

include π in
theorem contraction_test (hd : topologicalKrullDim X ≤ 2)
    [IsDominant f] [IsProper f] {H : X.Line} (ha : H.IsAmple)
    (n : ℕ) (x : X) (hn : ¬ IsClosed {((⇑f)^[n] x)})
    (hc : IsClosed {((⇑f)^[n+1] x)}) :
    ∃ t : Test X, (numClass ((morphismIterate f n).lineMap H)).val t ≠ 0 ∧
      ∀ m > n, (numClass ((morphismIterate f m).lineMap H)).val t = 0 := by
  have := IsProjective.isProper π
  have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
  have closed (m : ℕ) (y : X) (hy : IsClosed {y}) : IsClosed {((⇑f)^[m] y)} := by
    induction m with
    | zero => exact hy
    | succ m ih =>
      rw [iterate_succ_apply',← image_singleton]
      exact f.isClosedMap _ ih
  have h0 : ¬ IsClosed {x} := fun h => hn (closed n x h)
  have hg : x ≠ genericPoint X := by
    intro h
    apply hn
    rw [h,iterate_fixed (fixes_generic f)]
    rwa [h,iterate_fixed (fixes_generic f)] at hc
  obtain ⟨t,ht⟩ := point_test hd x h0 hg
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  obtain ⟨z,hz⟩ := ht.ge (show x ∈ closure {x} from subset_closure rfl)
  refine ⟨t,?_,fun m hm => ?_⟩
  · obtain ⟨y,hy,hyc⟩ := (isClosed_closure (s := ({x} : Set X))).exists_closed_singleton
      ⟨x,subset_closure rfl⟩
    obtain ⟨w,hw⟩ := ht.ge hy
    rw [eval_pull,Int.cast_ne_zero]
    apply degree_ne_of_separated (t.i ≫ π) t.dim _ ha z w
    rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hz,hw,iterate_apply,iterate_apply]
    intro h
    have eq : (⇑f)^[n] x = (⇑f)^[n] y := h.mem_closed (closed n y hyc) rfl
    exact hn (eq.symm ▸ closed n y hyc)
  · have cl : IsClosed {((⇑f)^[m] x)} := by
      rw [← Nat.sub_add_cancel hm,iterate_add_apply]
      exact closed _ _ hc
    have he (w : t.C) : (t.i ≫ morphismIterate f m) w = (⇑f)^[m] x := by
      rw [Scheme.Hom.comp_apply,iterate_apply]
      have hx : x ⤳ t.i w := specializes_iff_mem_closure.mpr (ht.le (mem_range_self w))
      exact (hx.map (f.continuous.iterate m)).mem_closed cl rfl
    rw [eval_pull,degree_zero_of_constant (t.i ≫ π) t.dim _ ha (fun y w =>
      (he y).trans (he w).symm),Int.cast_zero]

end DML.Numeric
