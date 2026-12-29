import FiniteGroupKernel
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import Mathlib.AlgebraicGeometry.Sites.Fpqc

noncomputable section
namespace DML.Elliptic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
theorem isogeny_dominates_division {K : Type} [Field K] [IsAlgClosed K]
    {G H : AGp (Sp K)} (a : G ⟶ H)
    [IsFinite a.alg.hom] [Etale a.alg.hom] [AlgebraicGeometry.Surjective a.alg.hom]
    [AlgebraicGeometry.IsReduced G.alg.X]
    [AlgebraicGeometry.IsReduced (pullback a.alg.hom a.alg.hom : Scheme)] :
    ∃ n : ℕ, 0 < n ∧ ∃ b : H.alg.X ⟶ G.alg.X,
      a.alg.hom ≫ b = (n : G.End).alg.hom ∧ b ≫ a.alg.hom = (n : H.End).alg.hom := by
  classical
  obtain ⟨n,hn,hker⟩ := finite_hom_kernel_annihilated a
  let m := (n : G.End).alg.hom
  let R : Scheme := pullback a.alg.hom a.alg.hom
  let l := pullback.fst a.alg.hom a.alg.hom
  let r := pullback.snd a.alg.hom a.alg.hom
  let πR := l ≫ G.alg.π
  have hπ : r ≫ G.alg.π = πR := by
    have hh := congrArg (· ≫ H.alg.π) (pullback.condition (f := a.alg.hom) (g := a.alg.hom))
    change r ≫ G.alg.π = l ≫ G.alg.π
    dsimp [l,r]
    simpa only [Category.assoc,SFT.Hom.over] using hh.symm
  have : LocallyOfFiniteType πR := inferInstanceAs (LocallyOfFiniteType (l ≫ G.alg.π))
  have hsep : IsSeparated G.alg.π := inferInstance
  have hlr : l ≫ m = r ≫ m := by
    apply Scheme.Hom.ext_geom G.alg.π (by
      have hm : m ≫ G.alg.π = G.alg.π := (n : G.End).alg.over
      rw [Category.assoc,Category.assoc,hm]
      exact hπ.symm) πR (Sp.pt (.id K))
    intro z
    let x : G.ratPt := ⟨l.pt z.val, by
      apply Scheme.pt.ext
      change (z.val.hom ≫ l) ≫ G.alg.π = (Sp.pt (.id K)).hom
      rw [Category.assoc]
      exact congrArg Scheme.pt.hom z.property⟩
    let y : G.ratPt := ⟨r.pt z.val, by
      apply Scheme.pt.ext
      change (z.val.hom ≫ r) ≫ G.alg.π = (Sp.pt (.id K)).hom
      rw [Category.assoc,hπ]
      exact congrArg Scheme.pt.hom z.property⟩
    have hxy : a.pt (Sp.pt (.id K)) x = a.pt (Sp.pt (.id K)) y := by
      apply AGp.pt.ext
      rw [← AGp.alg_val, ← AGp.alg_val]
      apply Scheme.pt.ext
      change (z.val.hom ≫ l) ≫ a.alg.hom = (z.val.hom ≫ r) ≫ a.alg.hom
      rw [Category.assoc,Category.assoc,pullback.condition]
    have hnxy := hker x y hxy
    apply Scheme.pt.ext
    have hv (t : G.ratPt) : t.val.hom ≫ m = (n • t : G.ratPt).val.hom := by
      have hh := congrArg Scheme.pt.hom (AGp.alg_val (n : G.End) t)
      change t.val.hom ≫ m = ((n : G.End).pt (Sp.pt (.id K)) t).val.hom at hh
      simpa only [AGp.natCast_pt,AddMonoidHom.nsmul_apply,AddMonoidHom.id_apply] using hh
    have hh := congrArg (fun t : G.ratPt => t.val.hom) hnxy
    rw [← hv x, ← hv y] at hh
    exact hh
  have : EffectiveEpi a.alg.hom := inferInstance
  have hfac {T : Scheme} (x y : T ⟶ G.alg.X)
      (h : x ≫ a.alg.hom = y ≫ a.alg.hom) : x ≫ m = y ≫ m := by
    let t := pullback.lift x y h
    calc
      _ = t ≫ (l ≫ m) := by rw [← Category.assoc,show t ≫ l = x from pullback.lift_fst ..]
      _ = t ≫ (r ≫ m) := by rw [hlr]
      _ = _ := by rw [← Category.assoc,show t ≫ r = y from pullback.lift_snd ..]
  let b := EffectiveEpi.desc a.alg.hom m (@hfac)
  have hb : a.alg.hom ≫ b = m := EffectiveEpi.fac a.alg.hom m (@hfac)
  refine ⟨n,hn,b,hb,?_⟩
  apply (cancel_epi a.alg.hom).mp
  rw [← Category.assoc,hb]
  have hc : a ≫ (n : H.End) = (n : G.End) ≫ a := by
    rw [AGp.end_natCast,AGp.end_natCast,Preadditive.comp_nsmul,Preadditive.nsmul_comp,
      Category.comp_id,Category.id_comp]
  have hh := congrArg (fun f : G ⟶ H => f.alg.hom) hc
  simpa only [AGp.comp_alg,SFT.comp_hom] using hh.symm

end DML.Elliptic
