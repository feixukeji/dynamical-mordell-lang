import QuadraticEigenvaluation

/-! Keep every boundary centre on the original map, including
the ones which move. Passing to a tail does not change this map. -/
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
open DML.Extension OAI.NumberTheory.Transcendence.MixedTate

omit [IsAlgClosed K] [CharZero K] [IsFinite f] [IsDominant f] in
def NormalizedChain.shift (c : NormalizedChain (base K) f) (a : ℕ) :
    NormalizedChain (base K) f where
  x i := c.x (a+i)
  prime i := c.prime (a+i)
  distinct := c.distinct.comp (fun _ _ h => Nat.add_left_cancel h)
  curves i := c.curves (a+i)
  step i := c.step (a+i)
  comm i := c.comm (a+i)

include hf hd hp hl

theorem all_centres_strict (c : NormalizedChain (base K) f)
    (ho : ∀ i, c.x i ∉ l.carrier) (hm : c.MarkedLow l.carrier)
    (hg : Tendsto (c.deg (hyperplane K)) atTop atTop)
    (i : ℕ) {p : space K} (hz : p ∈ c.centres l.carrier i) :
    p ∈ exceptionalPoints f ∧ StrictReturns f p d := by
  let b := NormalizedChain.shift c i
  have hb : Tendsto (b.deg (hyperplane K)) atTop atTop :=
    hg.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n i) tendsto_id)
  exact centre_strict hf hd hp l hl b (fun _ => ho _) (fun _ => hm _) hb hz

structure OriginalMarked (f : space K ⟶ space K) (l : Line K) (d : ℕ) where
  c : NormalizedChain (base K) f
  off : ∀ i, c.x i ∉ l.carrier
  low : c.MarkedLow l.carrier
  grows : Tendsto (c.deg (hyperplane K)) atTop atTop
  s : (space K).Raw
  u : (space K).Rawˣ
  regular : (hyperplane K).Reg s
  equation : ∀ z, ¬ IsUnit (s z) ↔ z ∈ l.carrier
  power : f.rawMap s = u.val * s^d

theorem original_marked (E : IntermediateField ℚ K) (hE : E.FG)
    [Algebra.IsAlgebraic E K] (bad : ¬ SchemeDML f) :
    Nonempty (OriginalMarked f l d) := by
  obtain ⟨c,ho,low,hg⟩ := (direct_marked_failure E hE f hf l.closed l.proper hl bad).normalize l.closed
  obtain ⟨s,u,hs,he,hpow⟩ := line_pull_power hf hd hp l hl
  exact ⟨⟨c,ho,low,hg,s,u,hs,he,hpow⟩⟩

theorem OriginalMarked.exceptional (w : OriginalMarked f l d)
    (i : ℕ) (z : w.c.E i) (hz : z ∈ w.c.places l.carrier i) :
    w.c.ν i z ∈ exceptionalPoints f ∧ StrictReturns f (w.c.ν i z) d :=
  all_centres_strict hf hd hp l hl w.c w.off w.low w.grows i (mem_image_of_mem _ hz)

omit [IsAlgClosed K] [CharZero K] [IsFinite f] [IsDominant f] hf hd hp hl in
theorem OriginalMarked.closed_branch (w : OriginalMarked f l d)
    (i : ℕ) (z : w.c.E i) (hz : z ∈ w.c.places l.carrier i) :
    IsClosed {z} :=
  w.c.place_isClosed w.off l.closed i z hz

theorem OriginalMarked.centre_square (w : OriginalMarked f l d)
    (i : ℕ) (z : w.c.E i) (hz : z ∈ w.c.places l.carrier i) :
    f (f (w.c.ν i z)) = w.c.ν i z :=
  line_exceptional_square hf hd hp l hl hz (w.exceptional hf hd hp l hl i z hz).1

omit [IsFinite f] [IsDominant f] in
theorem OriginalMarked.contact_lower (w : OriginalMarked f l d) :
    ∀ B : ℤ, ∀ᶠ i in atTop, ∀ z ∈ w.c.places l.carrier i, B < w.c.contact w.s i z :=
  w.c.contact_growth hf (ample K) (by omega) hp l.closed hl w.low w.off
    w.regular w.equation w.power w.grows

end DML.ProjectivePlane
