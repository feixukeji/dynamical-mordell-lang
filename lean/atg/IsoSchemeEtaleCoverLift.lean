import SchemeEtaleCoverOver

noncomputable section
namespace DML.Elliptic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
theorem transported_etale_cover_lift {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {G H : AGp (Sp K)} (hG : G.Good) (hH : H.Good)
    [IsProper G.alg.π] [IsProper H.alg.π]
    {X Y : Scheme.{0}} (π : X ⟶ Sp K) (ρ : Y ⟶ Sp K)
    (e : X ≅ G.alg.X) (e' : Y ≅ H.alg.X)
    (he : e.hom ≫ G.alg.π = π) (he' : e'.hom ≫ H.alg.π = ρ)
    (a : X ⟶ Y) (ha : a ≫ ρ = π) [IsFinite a] [Etale a] [AlgebraicGeometry.Surjective a]
    (f : Y ⟶ Y) (hf : f ≫ ρ = ρ) :
    ∃ n : ℕ, 0 < n ∧ ∃ (m : Y ⟶ Y) (b : Y ⟶ X) (F : Y ⟶ Y),
      IsFinite m ∧ Etale m ∧ AlgebraicGeometry.Surjective m ∧
      b ≫ a = m ∧ F ≫ m = m ≫ f ∧ m ≫ ρ = ρ ∧ b ≫ π = ρ ∧ F ≫ ρ = ρ := by
  classical
  have hi : e.inv ≫ π = G.alg.π := by rw [← he,← Category.assoc,e.inv_hom_id,Category.id_comp]
  have hi' : e'.inv ≫ ρ = H.alg.π := by rw [← he',← Category.assoc,e'.inv_hom_id,Category.id_comp]
  let a' := e.inv ≫ a ≫ e'.hom
  let f' := e'.inv ≫ f ≫ e'.hom
  have ha' : a' ≫ H.alg.π = G.alg.π := by
    dsimp [a']
    simp only [Category.assoc,he',ha,hi]
  have hf' : f' ≫ H.alg.π = H.alg.π := by
    dsimp [f']
    simp only [Category.assoc,he',hf,hi']
  have : IsFinite a' := inferInstanceAs (IsFinite (e.inv ≫ a ≫ e'.hom))
  have : Etale a' := inferInstanceAs (Etale (e.inv ≫ a ≫ e'.hom))
  have : AlgebraicGeometry.Surjective a' :=
    inferInstanceAs (AlgebraicGeometry.Surjective (e.inv ≫ a ≫ e'.hom))
  obtain ⟨n,hn,b',F',hbOver,hFOver,hba,hfin,het,hsur,hF'⟩ :=
    scheme_etale_cover_over_lift hG hH a' ha' f' hf'
  let m := (n : H.End).alg.hom
  have hm : m ≫ H.alg.π = H.alg.π := (n : H.End).alg.over
  have : IsFinite m := hfin
  have : Etale m := het
  have : AlgebraicGeometry.Surjective m := hsur
  let M := e'.hom ≫ m ≫ e'.inv
  let B := e'.hom ≫ b' ≫ e.inv
  let T := e'.hom ≫ F' ≫ e'.inv
  have hM : IsFinite M := inferInstanceAs (IsFinite (e'.hom ≫ m ≫ e'.inv))
  have hMe : Etale M := inferInstanceAs (Etale (e'.hom ≫ m ≫ e'.inv))
  have hMs : AlgebraicGeometry.Surjective M :=
    inferInstanceAs (AlgebraicGeometry.Surjective (e'.hom ≫ m ≫ e'.inv))
  refine ⟨n,hn,M,B,T,hM,hMe,hMs,?_,?_,?_,?_,?_⟩
  · dsimp [B,M]
    have hb'' : b' ≫ e.inv ≫ a = m ≫ e'.inv := by
      apply (cancel_mono e'.hom).mp
      calc
        (b' ≫ e.inv ≫ a) ≫ e'.hom = b' ≫ a' := by dsimp [a']; rw [Category.assoc,Category.assoc]
        _ = m := hba
        _ = (m ≫ e'.inv) ≫ e'.hom := by simp only [Category.assoc,e'.inv_hom_id,Category.comp_id]
    rw [Category.assoc,Category.assoc,hb'']
  · dsimp [T,M]
    calc
      (e'.hom ≫ F' ≫ e'.inv) ≫ (e'.hom ≫ m ≫ e'.inv) =
          e'.hom ≫ (F' ≫ m) ≫ e'.inv := by
            simp only [Category.assoc,e'.inv_hom_id_assoc]
      _ = e'.hom ≫ (m ≫ f') ≫ e'.inv := by rw [hF']
      _ = (e'.hom ≫ m ≫ e'.inv) ≫ f := by
        dsimp [f']
        simp only [Category.assoc,e'.hom_inv_id,Category.comp_id]
  · dsimp [M]
    simp only [Category.assoc,hi',hm,he']
  · dsimp [B]
    simp only [Category.assoc,hi]
    rw [hbOver, he']
  · dsimp [T]
    simp only [Category.assoc,hi',hFOver,he']

end DML.Elliptic
