import FibrationTrace
import FibrationLocalDegree

noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set TopologicalSpace Filter Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [X.IsSeparated] {π : X ⟶ Sp K} [IsProjective π]
    {f : X ⟶ X} [IsFinite f] {c : NormalizedChain π f}
    {b : source K ⟶ source K} [IsFinite b] (p : X ⟶ source K)
    (ho : p ≫ lineBase K = π) (hb : b ≫ lineBase K = lineBase K)
    (hc : f ≫ p = p ≫ b) [Flat (fibrationLift p f b hc)]

include ho hb in
omit [CharZero K] in
theorem fibration_separates (a : BaseTrace c b)
    (hv : ∀ i, a.v i = c.ν i ≫ p) {d : ℕ}
    (hdeg : ∀ x : X, IsClosed {x} → (fibrationLift p f b hc).finrank
       (fibrationLift p f b hc x) ≤ d) (i : ℕ) : a.Separates d i := by
  intro D _ q _ u _ hu hi hs hall
  let r (j) := u j ≫ c.ν (i+1)
  have hr (j) : r j ≫ π = q := by unfold r; rw [Category.assoc]; exact hu j
  obtain ⟨t,ht,hin⟩ := surface_specialization π q r hi hr
  have := IsProjective.isProper π
  have := IsProjective.isProper q
  have : IsProper (r 0 ≫ π) := by rw [hr]; infer_instance
  have := IsProper.of_comp (r 0) π
  have ht' : IsClosed {r 0 t} := by rw [← image_singleton]; exact (r 0).isClosedMap _ ht
  have eq (j) : r j ≫ f = r 0 ≫ f := by
    unfold r NormalizedChain.ν
    rw [Category.assoc (u j),Category.assoc (u 0),← c.comm,
      ← Category.assoc (u j),← Category.assoc (u 0),hs j 0]
  have ep (j) : r j ≫ p = r 0 ≫ p := by
    change (u j ≫ c.ν (i+1)) ≫ p = (u 0 ≫ c.ν (i+1)) ≫ p
    simpa only [Category.assoc,← hv] using hall j 0
  exact fibration_point_card π (lineBase K) p ho f b hb hc ht' (hdeg _ ht')
    (fun j => r j t) hin (fun j => ⟨congrArg (fun g : D ⟶ X => g t) (eq j),
      congrArg (fun g : D ⟶ source K => g t) (ep j)⟩)

include ho hb in
theorem fibration_exclude_normalized
    (hf : f ≫ π = π) {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H^d))
    (hpolar : (b.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d))
    [IsDominant b] (hn : ¬ LinePCF b)
    (hbound : ∃ B : ℤ, ∀ x : X, Order.height x = 1 → IsClosed {p x} → weight H x ≤ B)
    (hdeg : ∀ x : X, IsClosed {x} → (fibrationLift p f b hc).finrank
       (fibrationLift p f b hc x) ≤ d)
    (hk : LowCanonical c) : ¬ Tendsto (fun i => weight H (c.x i)) atTop atTop := by
  intro hg
  let a := fibrationTrace (c := c) p ho hc hbound hg
  apply a.exclude hf ha hd hp hpolar hb hn hk
    (Eventually.of_forall (fibration_separates p ho hb hc a (fun _ => rfl) hdeg))
  exact tendsto_atTop_mono (fun i => (c.curves i).degree_ge (c.prime i) ha) hg

end DML.ProjectivePlane
