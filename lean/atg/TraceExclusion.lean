module

public import SplitDirections

/-! The numerical and splitting argument of Proposition base. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

variable {X : Scheme.{0}} {π : X ⟶ Sp K} {f : X ⟶ X} {c : NormalizedChain π f}
    {b : source K ⟶ source K}

namespace BaseTrace

variable (a : BaseTrace c b) (hf : f ≫ π = π)
    {H : X.Line} (ha : H.IsAmple) {d : ℕ} (hd : 1 < d)
    (hp : (f.lineMap H).Isomorphic (H ^ d))
    (hb : (b.lineMap (lineBundle K)).Isomorphic (lineBundle K ^ d))

include hf ha hd hp hb in
theorem exclude [X.IsSeparated] [IsDominant b] (ho : b ≫ lineBase K = lineBase K)
    (hn : ¬ LinePCF b) (hk : LowCanonical c) (hs : ∀ᶠ i in atTop, a.Separates d i) :
    ¬ Tendsto (c.deg H) atTop atTop := by
  intro hg
  obtain ⟨l,hl⟩ := (nonpcf_pair_bound b ho hd hb hn).exists
  have ht := a.grows hf ha (by omega : 0 < d) hp hb hg
  let E := 4 * (↑(d+1 : ℕ) : ℤ) * (d:ℤ)^(l+1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp a.horizontal
  obtain ⟨i,hi,hse,hNi,hgt⟩ := ((c.step_large hf ha (by omega : 0 < d) hp hg).and_eventually
    (hs.and ((eventually_ge_atTop N).and (ht.eventually (eventually_gt_atTop E))))).exists
  obtain ⟨_,_⟩ := hN i hNi
  obtain ⟨_,_⟩ := hN (i+1+l) (by omega)
  exact hgt.not_ge (a.step_bound hf hb hl hk i hse hi)

end BaseTrace

end DML.ProjectivePlane
