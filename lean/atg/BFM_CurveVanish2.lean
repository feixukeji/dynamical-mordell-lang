import BFM_CurveVanish
import OAI.NumberTheory.Transcendence.Geo.QC.AcyclicPD
import Mathlib.RingTheory.Nakayama

noncomputable section

namespace DML.BoundedFamilyMain.CurveVanish

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Function Filter
open TopologicalSpace Order
open scoped Topology Classical
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification DML.BoundedFamily
open ModSh

variable (k : Type) [Field k]

private theorem planeNNoetherian_2 (N : ℕ) : IsLocallyNoetherian (PN k N) :=
  QC.Plane.locally_noetherian k (Fin (N + 1))

attribute [local instance] planeNNoetherian_2

local instance instModuleKStalkPN2 {N : ℕ} (Q : ModSh.{0, 0, 0} (PN k N).𝒪) (x : PN k N) :
    Module k (Q x) :=
  Module.compHom (Q x) ((πPN k N).spStalk x)

/-- On `ℙ^N_k` with `N ≥ 2`, `H^1(ℙ^N_k, 𝒪(a)) = 0` for every integer `a : ℤ`. -/
theorem H1_PN_all_vanish {N : ℕ} (_hN : 2 ≤ N) (a : ℤ) :
    Subsingleton (((O1N k N ^ a).toMod).H 1) := by
  have : IsProjective (πPN k N) := inferInstance
  have hcard : Nat.card (Fin (N + 1)) = N + 1 := Nat.card_fin (N + 1)
  exact (QC.Plane.twist_cohom k (Fin (N + 1))).vanish a 1
    (fun _ h => absurd h (by decide))
    (fun _ h => by rw [hcard] at h; omega)

/-- Short exact sequence of `ModSh` from a subsheaf `P : Q.Sub`: `0 → P.mod → Q → P.quotient → 0`. -/
lemma shortExact_of_sub {N : ℕ} {Q : ModSh.{0, 0, 0} (PN k N).𝒪} (P : Q.Sub) :
    ShortExact P.subtype P.mkQ :=
  P.shortExact

/-- Twisting a short exact sequence of `ModSh` by a line bundle `L` preserves short exactness. -/
lemma shortExact_twist {N : ℕ} {M₁ M₂ M₃ : ModSh.{0, 0, 0} (PN k N).𝒪}
    {u : M₁.Hom M₂} {p : M₂.Hom M₃} (h : ShortExact u p) (L : (PN k N).Line) :
    ShortExact (u.twist L) (p.twist L) where
  inj := h.inj
  exact := h.exact
  surj := h.surj

/-- Lifting a global section along a short exact sequence `0 → M₁ → M₂ → M₃ → 0`:
if `v.sections y₀ = 0`, then `y₀ = u.sections x₀` for some `x₀ : M₁.Sections`. -/
lemma shortExact_lift_sections {N : ℕ} {M₁ M₂ M₃ : ModSh.{0, 0, 0} (PN k N).𝒪}
    {u : M₁.Hom M₂} {v : M₂.Hom M₃} (s : ShortExact u v)
    {y₀ : M₂.Sections} (hy₀ : v.sections y₀ = 0) :
    ∃ x₀ : M₁.Sections, u.sections x₀ = y₀ := by
  have hvH0 : v.H 0 (M₂.hZero y₀) = 0 :=
    (v.H_hZero y₀).trans (by rw [hy₀, map_zero])
  obtain ⟨a, ha⟩ := (s.les.mid 0 (M₂.hZero y₀)).mp hvH0
  obtain ⟨x₀, rfl⟩ := M₁.hZero.surjective a
  exact ⟨x₀, M₂.hZero.injective ((u.H_hZero x₀).symm.trans ha)⟩

/-- Helper: in any topological space, a finite set of closed points is closed. -/
private lemma isClosed_finset {X : Type*} [TopologicalSpace X] (T : Finset X)
    (hT : ∀ y ∈ T, IsClosed ({y} : Set X)) : IsClosed (T : Set X) := by
  classical
  induction T using Finset.induction with
  | empty => simp only [Finset.coe_empty]; exact isClosed_empty
  | @insert a t ha ih =>
    rw [Finset.coe_insert]
    exact (hT a (Finset.mem_insert_self a t)).union
      (ih fun z hz => hT z (Finset.mem_insert_of_mem hz))

private lemma subsingleton_H_of_hom_retraction {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : B →+ A) (g : A →+ B) (hgf : g.comp f = AddMonoidHom.id B) [hA : Subsingleton A] :
    Subsingleton B := ⟨fun a b => by
  have h1 : g (f a) = g (f b) := congrArg g (@Subsingleton.elim A hA (f a) (f b))
  have ha : g (f a) = a := DFunLike.congr_fun hgf a
  have hb : g (f b) = b := DFunLike.congr_fun hgf b
  rw [ha, hb] at h1
  exact h1⟩

private lemma subsingleton_H_of_iso_Hom {X : Scheme.{0}} {U : X.Opens}
    {M₁ M₂ : ModSh.{0, 0, 0} (X.𝒪.onSet U)}
    (f : M₁.Hom M₂) (g : M₂.Hom M₁) (hfg : f.comp g = ModSh.Hom.id M₂)
    {i : ℤ} [hM₁ : Subsingleton ↑(M₁.H i)] : Subsingleton ↑(M₂.H i) := by
  have hcomp : (f.H i).comp (g.H i) = AddMonoidHom.id ↑(M₂.H i) := by
    rw [← ModSh.Hom.comp_H, hfg, ModSh.Hom.id_H]
  exact subsingleton_H_of_hom_retraction (g.H i) (f.H i) hcomp

set_option maxHeartbeats 800000 in
/-- For `Q.QC` supported on a finite set `S` of closed points and any `m : ℕ`,
`(Q.twist (O1N k N ^ (m : ℤ))).Acyclic`. -/
theorem acyclic_twist_of_finite_support {N : ℕ} {Q : ModSh.{0, 0, 0} (PN k N).𝒪} (hQ : Q.QC)
    (S : Finset (PN k N)) (hSclosed : ∀ x ∈ S, IsClosed ({x} : Set (PN k N)))
    (hsupp : ∀ x ∉ S, Subsingleton (Q x)) (m : ℕ) :
    (Q.twist (O1N k N ^ (m : ℤ))).Acyclic := by
  let L : (PN k N).Line := O1N k N ^ (m : ℤ)
  let Qt := Q.twist L
  have hQt_QC : Qt.QC := hQ.twist L
  have hQt_supp : ∀ x ∉ S, Subsingleton (Qt x) := fun x hxS => by
    have : Subsingleton (Q x) := hsupp x hxS
    refine ⟨fun a b => ?_⟩
    obtain ⟨u, _⟩ := L.exists_frame x
    have hu1 : (show (PN k N).Os x from u.val x) * (show (PN k N).Os x from (u⁻¹).val x) = 1 :=
      congrFun (congrArg Units.val (mul_inv_cancel u)) x
    have h1 : (show (PN k N).Os x from (u⁻¹).val x) • a =
        (show (PN k N).Os x from (u⁻¹).val x) • b :=
      @Subsingleton.elim (Q x) (hsupp x hxS) _ _
    calc a = ((show (PN k N).Os x from u.val x) * (show (PN k N).Os x from (u⁻¹).val x)) • a := by
          rw [hu1, one_smul]
      _ = (show (PN k N).Os x from u.val x) • ((show (PN k N).Os x from (u⁻¹).val x) • a) :=
          mul_smul _ _ _
      _ = (show (PN k N).Os x from u.val x) • ((show (PN k N).Os x from (u⁻¹).val x) • b) := by
          rw [h1]
      _ = ((show (PN k N).Os x from u.val x) * (show (PN k N).Os x from (u⁻¹).val x)) • b :=
          (mul_smul _ _ _).symm
      _ = b := by rw [hu1, one_smul]
  have hQt_ac_zero : ∀ (U : (PN k N).Opens), (∀ x ∈ U, x ∉ S) →
      ∀ i : ℤ, Subsingleton (((Qt.ab.single 0).openCx U).H i) := by
    intro U hU i
    refine (Qt.ab.single 0).cochains_H_zero ((TopSite (PN k N)).yon U) i fun p hp j _ => ?_
    rw [Cx.exact_iff]
    intro x _
    have hsub : Subsingleton (((Qt.ab.single 0).stalk p).E j) := by
      refine ⟨fun a b => ?_⟩
      apply Cx.single.ext
      have := hQt_supp p (hU p hp.down)
      exact Subsingleton.elim (α := Qt p) (Cx.single.val a) (Cx.single.val b)
    exact ⟨0, @Subsingleton.elim _ hsub _ x⟩
  have hS_cl : IsClosed (S : Set (PN k N)) := isClosed_finset S hSclosed
  let U0 : (PN k N).Opens := ⟨(S : Set (PN k N))ᶜ, hS_cl.isOpen_compl⟩
  have hU_ex : ∀ x : PN k N, ∃ U : (PN k N).Opens,
      x ∈ S → IsAffineOpen U ∧ x ∈ U ∧ (∀ z ∈ U, z ∈ S → z = x) ∧
        (∀ i : ℤ, 0 < i → Subsingleton (((Qt.ab.single 0).openCx U).H i)) := by
    intro x
    by_cases hxS : x ∈ S
    · have hopen : (((S.erase x : Finset (PN k N)) : Set (PN k N))ᶜ) ∈ 𝓝 x :=
        (isClosed_finset (S.erase x) fun z hz =>
          hSclosed z (Finset.mem_of_mem_erase hz)).isOpen_compl.mem_nhds (by simp)
      obtain ⟨W, hW_aff, hxW, hW_sub⟩ := ModSh.exists_affine hopen
      have hW_iso : ∀ z ∈ W, z ∈ S → z = x := by
        intro z hz hzS
        by_contra hne
        exact hW_sub hz (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hzS⟩))
      obtain ⟨u₀, hu₀⟩ := L.exists_frame x
      let ux : (PN k N).Os x := u₀.val x
      let uix : (PN k N).Os x := (u₀⁻¹).val x
      have huix_mul : uix * ux = 1 := congrFun (congrArg Units.val (inv_mul_cancel u₀)) x
      obtain ⟨c₀, hc₀⟩ : ∃ c₀ : (PN k N).Os x, c₀ * uix = 1 :=
        ⟨ux, by rw [mul_comm]; exact huix_mul⟩
      obtain ⟨Vc, hxVc, c_raw, hc_reg, hc_eq⟩ := (PN k N).𝒪.sheets.exists_good c₀
      obtain ⟨Vd, hxVd, d_raw, hd_reg, hd_eq⟩ := (PN k N).𝒪.sheets.exists_good uix
      let c_raw' : (PN k N).𝒪.Raw := fun z =>
        if hz : Nonempty ((TopSite (PN k N)).ptOver Vc z) then c_raw z hz.some else 0
      let d_raw' : (PN k N).𝒪.Raw := fun z =>
        if hz : Nonempty ((TopSite (PN k N)).ptOver Vd z) then d_raw z hz.some else 0
      have hc_regAt : (PN k N).𝒪.RegAt x c_raw' :=
        ⟨Vc, hxVc.down, hc_reg.congr fun z hz => by
          have hne : Nonempty ((TopSite (PN k N)).ptOver Vc z) := ⟨hz⟩
          dsimp only [c_raw']
          rw [dite_eq_left hne, Subsingleton.elim hz hne.some]⟩
      have hd_regAt : (PN k N).𝒪.RegAt x d_raw' :=
        ⟨Vd, hxVd.down, hd_reg.congr fun z hz => by
          have hne : Nonempty ((TopSite (PN k N)).ptOver Vd z) := ⟨hz⟩
          dsimp only [d_raw']
          rw [dite_eq_left hne, Subsingleton.elim hz hne.some]⟩
      have hev_prod : ∀ᶠ z in 𝓝 x, c_raw' z * d_raw' z = 1 := by
        have hprod_reg : (PN k N).𝒪.RegAt x (c_raw' * d_raw') := hc_regAt.mul hd_regAt
        have h1_reg : (PN k N).𝒪.RegAt x 1 := (PN k N).𝒪.regAt_one x
        have hval : (c_raw' * d_raw') x = (1 : (PN k N).𝒪.Raw) x := by
          change c_raw' x * d_raw' x = 1
          have hc_x : c_raw' x = c₀ := by
            have hne : Nonempty ((TopSite (PN k N)).ptOver Vc x) := ⟨hxVc⟩
            dsimp only [c_raw']
            rw [dite_eq_left hne, Subsingleton.elim hne.some hxVc]
            exact hc_eq
          have hd_x : d_raw' x = uix := by
            have hne : Nonempty ((TopSite (PN k N)).ptOver Vd x) := ⟨hxVd⟩
            dsimp only [d_raw']
            rw [dite_eq_left hne, Subsingleton.elim hne.some hxVd]
            exact hd_eq
          rw [hc_x, hd_x]
          exact hc₀
        exact hprod_reg.eventuallyEq h1_reg hval
      have hu₀' : ∀ᶠ z in 𝓝 x, L.RegAt z u₀.val := hu₀.eventually
      have hev_all : ∀ᶠ z in 𝓝 x, z ∈ Vc ∧ z ∈ Vd ∧ z ∈ W ∧ c_raw' z * d_raw' z = 1 ∧ L.RegAt z u₀.val := by
        filter_upwards [Vc.isOpen.mem_nhds hxVc.down, Vd.isOpen.mem_nhds hxVd.down,
          W.isOpen.mem_nhds hxW, hev_prod, hu₀'] with z hzVc hzVd hzW hp hL
        exact ⟨hzVc, hzVd, hzW, hp, hL⟩
      obtain ⟨U, hU_aff, hxU, hU_sub⟩ := ModSh.exists_affine hev_all
      refine ⟨U, fun _ => ⟨hU_aff, hxU, fun z hz hzS => hW_iso z (hU_sub hz).2.2.1 hzS, ?_⟩⟩
      change Qt.AcyclicOn ((TopSite (PN k N)).yon U)
      rw [OAI.NumberTheory.Transcendence.ModSh.acyclicOn_iff_onSet]
      intro i hi
      have hQ_ac : Subsingleton ((Q.onSet U).H i) :=
        (OAI.NumberTheory.Transcendence.ModSh.acyclicOn_iff_onSet Q U).mp (hQ.acyclicOn hU_aff) i hi
      let QU := Q.onSet U
      let QtU := Qt.onSet U
      have hcU_reg' : (PN k N).𝒪.RegOn (U : Set (PN k N)) c_raw' := fun z hz =>
        ⟨Vc ⊓ U, ⟨(hU_sub hz).1, hz⟩,
          (hc_reg.res (homOfLE inf_le_left)).congr fun q hq => by
            have hne : Nonempty ((TopSite (PN k N)).ptOver Vc q) := ⟨⟨hq.down.1⟩⟩
            dsimp only [c_raw']
            rw [dite_eq_left hne, Subsingleton.elim ⟨hq.down.1⟩ hne.some]⟩
      have hdU_reg' : (PN k N).𝒪.RegOn (U : Set (PN k N)) d_raw' := fun z hz =>
        ⟨Vd ⊓ U, ⟨(hU_sub hz).2.1, hz⟩,
          (hd_reg.res (homOfLE inf_le_left)).congr fun q hq => by
            have hne : Nonempty ((TopSite (PN k N)).ptOver Vd q) := ⟨⟨hq.down.1⟩⟩
            dsimp only [d_raw']
            rw [dite_eq_left hne, Subsingleton.elim ⟨hq.down.1⟩ hne.some]⟩
      let a_fun : ∀ z : U, ((PN k N).𝒪.onSet U).stalk z := fun z => d_raw' z.1 * u₀.val z.1
      let b_fun : ∀ z : U, ((PN k N).𝒪.onSet U).stalk z := fun z => c_raw' z.1 * (u₀⁻¹).val z.1
      have hα_reg : Q.HomRegOn Qt (U : Set (PN k N)) (fun z =>
          { toFun := fun v => (d_raw' z * u₀.val z) • v
            map_add' := fun _ _ => smul_add _ _ _
            map_smul' := fun r v => smul_comm _ r v }) := fun z hz s hs => by
        have hLz : L.RegAt z u₀.val := (hU_sub hz).2.2.2.2
        have hdz : (PN k N).𝒪.RegAt z d_raw' := hdU_reg' hz
        have hds : Q.RegAt z (d_raw' • s) := hdz.smul hs
        refine hLz.twist_iff.mpr ?_
        have heq : (u₀⁻¹).val • (fun y => (d_raw' y * u₀.val y) • s y) = d_raw' • s := by
          funext y
          change (u₀⁻¹).val y • ((d_raw' y * u₀.val y) • s y) = d_raw' y • s y
          have hu1 : (u₀⁻¹).val y * u₀.val y = 1 := congrFun (congrArg Units.val (inv_mul_cancel u₀)) y
          calc (u₀⁻¹).val y • ((d_raw' y * u₀.val y) • s y)
              = ((u₀⁻¹).val y * (d_raw' y * u₀.val y)) • s y := smul_smul _ _ _
            _ = (d_raw' y * ((u₀⁻¹).val y * u₀.val y)) • s y := by congr 1; ring
            _ = d_raw' y • s y := by rw [hu1, mul_one]
        change Q.RegAt z ((u₀⁻¹).val • (fun y => (d_raw' y * u₀.val y) • s y))
        rw [heq]
        exact hds
      have hβ_reg : Qt.HomRegOn Q (U : Set (PN k N)) (fun z =>
          { toFun := fun v => (c_raw' z * (u₀⁻¹).val z) • v
            map_add' := fun _ _ => smul_add _ _ _
            map_smul' := fun r v => smul_comm _ r v }) := fun z hz s hs => by
        have hLz : L.RegAt z u₀.val := (hU_sub hz).2.2.2.2
        have hcz : (PN k N).𝒪.RegAt z c_raw' := hcU_reg' hz
        have heq2 : (fun y => (c_raw' y * (u₀⁻¹).val y) • s y) = c_raw' • ((u₀⁻¹).val • s) := by
          funext y
          change (c_raw' y * (u₀⁻¹).val y) • s y = c_raw' y • ((u₀⁻¹).val y • s y)
          exact (smul_smul _ _ _).symm
        change Q.RegAt z (fun y => (c_raw' y * (u₀⁻¹).val y) • s y)
        rw [heq2]
        exact hcz.smul (hLz.twist_iff.mp hs)
      let αU : QU.Hom QtU :=
        { stalk := fun (z : U) =>
            { toFun := fun (v : QU z) => (show ((PN k N).𝒪.onSet U).stalk z from d_raw' z.1 * u₀.val z.1) • v
              map_add' := fun _ _ => smul_add _ _ _
              map_smul' := fun r v => smul_comm _ r v }
          good := (ModSh.homRegOn_iff_map U.isOpen).mp hα_reg }
      let βU : QtU.Hom QU :=
        { stalk := fun (z : U) =>
            { toFun := fun (v : QtU z) => (show ((PN k N).𝒪.onSet U).stalk z from c_raw' z.1 * (u₀⁻¹).val z.1) • v
              map_add' := fun _ _ => smul_add _ _ _
              map_smul' := fun r v => smul_comm _ r v }
          good := (ModSh.homRegOn_iff_map U.isOpen).mp hβ_reg }
      have hαβU : αU.comp βU = ModSh.Hom.id QtU := by
        apply ModSh.Hom.ext
        funext z
        apply LinearMap.ext
        intro v
        let vQt : Qt z.1 := v
        change (d_raw' z.1 * u₀.val z.1) • ((c_raw' z.1 * (u₀⁻¹).val z.1) • vQt) = vQt
        have hcd : d_raw' z.1 * c_raw' z.1 = 1 := by
          rw [mul_comm]; exact (hU_sub z.2).2.2.2.1
        have huu : u₀.val z.1 * (u₀⁻¹).val z.1 = 1 := congrFun (congrArg Units.val (mul_inv_cancel u₀)) z.1
        rw [smul_smul]
        have h1 : (d_raw' z.1 * u₀.val z.1) * (c_raw' z.1 * (u₀⁻¹).val z.1) = 1 := by
          calc (d_raw' z.1 * u₀.val z.1) * (c_raw' z.1 * (u₀⁻¹).val z.1)
              = (d_raw' z.1 * c_raw' z.1) * (u₀.val z.1 * (u₀⁻¹).val z.1) := by ring
            _ = 1 * 1 := by rw [hcd, huu]
            _ = 1 := one_mul 1
        rw [h1, one_smul]
      have : Subsingleton ↑(QU.H i) := hQ_ac
      exact subsingleton_H_of_iso_Hom (M₁ := QU) (M₂ := QtU) αU βU hαβU (i := i)
    · exact ⟨⊥, fun h => (hxS h).elim⟩
  choose U hU using hU_ex
  have hmem_sup : ∀ {T : Finset (PN k N)} {z : PN k N},
      z ∈ (T.sup U : (PN k N).Opens) → ∃ y ∈ T, z ∈ U y := by
    intro T
    induction T using Finset.induction with
    | empty => intro z hz; simp at hz
    | @insert a t ha ih =>
      intro z hz
      rw [Finset.sup_insert] at hz
      rcases hz with hza | hzt
      · exact ⟨a, Finset.mem_insert_self a t, hza⟩
      · obtain ⟨y, hyt, hzy⟩ := ih hzt
        exact ⟨y, Finset.mem_insert_of_mem hyt, hzy⟩
  have hcov : ∀ (T : Finset (PN k N)), T ⊆ S →
      ∀ i : ℤ, 0 < i → Subsingleton (((Qt.ab.single 0).openCx (U0 ⊔ T.sup U)).H i) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _ i _
      simp only [Finset.sup_empty, sup_bot_eq]
      exact hQt_ac_zero U0 (fun _ hx => hx) i
    | @insert x T' hx ih =>
      intro hTS i hi
      have hreassoc : U0 ⊔ (insert x T').sup U = (U0 ⊔ T'.sup U) ⊔ U x := by
        rw [Finset.sup_insert, sup_comm (U x), ← sup_assoc]
      rw [hreassoc]
      have h1 : Subsingleton (((Qt.ab.single 0).openCx (U0 ⊔ T'.sup U)).H i) :=
        ih (Finset.Subset.trans (Finset.subset_insert x T') hTS) i hi
      have hxS : x ∈ S := hTS (Finset.mem_insert_self x T')
      have h2 : Subsingleton (((Qt.ab.single 0).openCx (U x)).H i) := (hU x hxS).2.2.2 i hi
      have h3 : Subsingleton (((Qt.ab.single 0).openCx ((U0 ⊔ T'.sup U) ⊓ U x)).H (i - 1)) := by
        refine hQt_ac_zero _ (fun z hz hzS => ?_) (i - 1)
        have hzx : z = x := (hU x hxS).2.2.1 z hz.2 hzS
        subst hzx
        rcases hz.1 with hzU0 | hzSup
        · exact hzU0 hzS
        · obtain ⟨y, hyT', hzy⟩ := hmem_sup hzSup
          have hyS : y ∈ S := hTS (Finset.mem_insert_of_mem hyT')
          have hzy_eq : z = y := (hU y hyS).2.2.1 z hzy hzS
          exact hx (hzy_eq ▸ hyT')
      exact CxSh.vanishes_sup (Qt.ab.single 0) (U0 ⊔ T'.sup U) (U x) i h1 h2 h3
  have htop : U0 ⊔ S.sup U = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hxS : x ∈ S
    · exact Or.inr (Finset.le_sup (f := U) hxS (hU x hxS).2.1)
    · exact Or.inl hxS
  intro i hi
  have hsup_ac := hcov S Finset.Subset.rfl i hi
  rw [htop] at hsup_ac
  exact ((Qt.ab.single 0).topRes_qiso i).1.subsingleton

/-- Helper: sum of `finrank k (Q x)` over a finite set `pts` equals `finrank k (S (πPN k N) Q)`. -/
theorem finrank_sections_eq_sum_finrank {N : ℕ}
    {Q : ModSh.{0, 0, 0} (PN k N).𝒪} (hQ : Q.FP)
    (pts : Finset (PN k N)) (hSclosed : ∀ y ∈ pts, IsClosed ({y} : Set (PN k N)))
    (hsupp : ∀ x ∉ pts, Subsingleton (Q x)) :
    Module.finrank k (S (πPN k N) Q) = ∑ x ∈ pts, Module.finrank k (Q x) := by
  have : ∀ i : pts, Module.Finite k (Q.stalk i.1) := fun i =>
    finite_stalk_of_fp_finite_support k hQ pts hSclosed hsupp i.1
  let eM : S (πPN k N) Q ≃ₗ[k] (∀ x : pts, Q x.1) :=
    { toFun := fun s x => s.app x.1 ()
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => by
        have hEr_cl : ∀ y : pts, IsClosed ((pts.erase y.1 : Finset (PN k N)) : Set (PN k N)) := fun y =>
          isClosed_finset (pts.erase y.1) fun z hz => hSclosed z (Finset.mem_of_mem_erase hz)
        have hsec_y : ∀ y : pts, ∃ W : (PN k N).Opens,
            ∃ hyW : y.1 ∈ W, ∃ sW : Q.Sec W,
              (∀ z (hz : z ∈ W), sW.app z ⟨hz⟩ = if h : z ∈ pts then f ⟨z, h⟩ else (0 : Q z)) := by
          intro y
          let UEr : (PN k N).Opens := ⟨((pts.erase y.1 : Finset (PN k N)) : Set (PN k N))ᶜ, (hEr_cl y).isOpen_compl⟩
          obtain ⟨V0, hyV0, rV0, hrV0, heqV0⟩ := Q.sheets.exists_good (f y)
          let W : (PN k N).Opens := V0 ⊓ UEr
          have hyW : y.1 ∈ W := ⟨hyV0.down, by simp [UEr]⟩
          refine ⟨W, hyW, Sheets.mkSec Q.sheets (fun z hz => rV0 z ⟨hz.down.1⟩) (hrV0.res (homOfLE inf_le_left)), fun z hz => ?_⟩
          split_ifs with hzpts
          · have hzy : z = y.1 := by
              by_contra hne
              exact hz.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hzpts⟩))
            subst hzy
            exact heqV0
          · exact @Subsingleton.elim (Q z) (hsupp z hzpts) _ 0
        choose W hW sW hsW using hsec_y
        have hmem_sup : ∀ {T : Finset pts} {z : PN k N},
            z ∈ (T.sup W : (PN k N).Opens) → ∃ y : pts, z ∈ W y := by
          intro T
          induction T using Finset.induction with
          | empty => intro z hz; simp at hz
          | @insert b t hb ih =>
            intro z hz; rw [Finset.sup_insert] at hz
            rcases hz with hzb | hzt
            · exact ⟨b, hzb⟩
            · exact ih hzt
        let Wcov : (PN k N).Opens := Finset.univ.sup W
        let fam_cov : (TopSite (PN k N)).Fam Q Wcov := fun z hz =>
          (sW (hmem_sup hz.down).choose).app z ⟨(hmem_sup hz.down).choose_spec⟩
        have hW_le_cov : ∀ y : pts, W y ≤ Wcov := fun y =>
          Finset.le_sup (f := W) (Finset.mem_univ y)
        have hfam_cov_good : Q.sheets.Good (U := Wcov) fam_cov := by
          refine Q.sheets.locality fun p hp => ?_
          obtain ⟨y, hpy⟩ := hmem_sup hp.down
          refine ⟨W y, ⟨hpy⟩, homOfLE (hW_le_cov y), rfl, ?_⟩
          have hEq : (fun q (z : (TopSite (PN k N)).ptOver (W y) q) =>
              fam_cov q ((TopSite (PN k N)).map (homOfLE (hW_le_cov y)) q z)) =
              (fun q z => (sW y).app q z) := by
            funext q z
            dsimp only [fam_cov]
            have h1 := hsW y q z.down
            have h2 := hsW (hmem_sup (hW_le_cov y z.down)).choose q (hmem_sup (hW_le_cov y z.down)).choose_spec
            exact h2.trans h1.symm
          rw [hEq]
          exact (sW y).map (U := W y) (s := fun _ z => z) ((TopSite (PN k N)).chart_good_id (W y))
        let fam : (TopSite (PN k N)).Fam Q ⊤ := fun p _ =>
          if h : p ∈ pts then f ⟨p, h⟩ else (0 : Q p)
        have hgood : Q.sheets.Good (U := ⊤) fam := by
          refine Q.sheets.locality fun p _ => ?_
          by_cases hpS : p ∈ pts
          · refine ⟨Wcov, ⟨hW_le_cov ⟨p, hpS⟩ (hW ⟨p, hpS⟩)⟩, homOfLE le_top, rfl, ?_⟩
            have hEq : (fun q (z : (TopSite (PN k N)).ptOver Wcov q) =>
                fam q ((TopSite (PN k N)).map (homOfLE le_top) q z)) = fam_cov := by
              funext q z
              obtain ⟨y, hqy⟩ := hmem_sup z.down
              have h1 := hsW y q hqy
              dsimp only [fam_cov]
              have h2 := hsW (hmem_sup z.down).choose q (hmem_sup z.down).choose_spec
              change (if h : q ∈ pts then f ⟨q, h⟩ else (0 : Q q)) = _
              rw [← h2]
            rw [hEq]
            exact hfam_cov_good
          · refine ⟨⟨(pts : Set (PN k N))ᶜ, (isClosed_finset pts hSclosed).isOpen_compl⟩, ⟨hpS⟩,
              homOfLE le_top, rfl, ?_⟩
            have hEq : (fun q (z : (TopSite (PN k N)).ptOver ⟨(pts : Set (PN k N))ᶜ, (isClosed_finset pts hSclosed).isOpen_compl⟩ q) =>
                fam q ((TopSite (PN k N)).map (homOfLE le_top) q z)) = 0 := by
              funext q z
              change (if h : q ∈ pts then f ⟨q, h⟩ else (0 : Q q)) = 0
              have hqnot : q ∉ pts := z.down
              simp [hqnot]
            rw [hEq]
            exact Q.sheets.good_zero _
        exact ({ app := fun p _ => fam p ⟨trivial⟩
                 map := fun U _ _ => by
                   have hres := hgood.res (homOfLE (le_top : U ≤ ⊤))
                   exact hres } : Q.Sections)
      left_inv := fun s => by
        exact sections_restrict_inj k pts hsupp fun x hxS => by
          change (if h : x ∈ pts then s.app x () else (0 : Q x)) = s.app x ()
          simp [hxS]
      right_inv := fun f => by
        funext ⟨x, hxS⟩
        change (if h : x ∈ pts then f ⟨x, h⟩ else (0 : Q x)) = f ⟨x, hxS⟩
        simp [hxS] }
  rw [eM.finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort pts (fun x => Module.finrank k (Q x))

/-- Helper: `(πPN k N).spStalk z c` equals the germ of `c` on `πPN k N ⁻¹ᵁ ⊤`. -/
private lemma spStalk_eq_germ_top {N : ℕ} (z : PN k N) (c : k) :
    (πPN k N).spStalk z c =
      (PN k N).germOs ((πPN k N) ⁻¹ᵁ ⊤) z trivial
        ((πPN k N).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) := by
  change (πPN k N).mapOs z (Sp.raw c (πPN k N z)) = _
  rw [Sp.raw_eq_germ]
  exact (πPN k N).mapOs_germOs ⊤ z trivial _

private lemma exists_residue_retraction_2 [IsAlgClosed k] {N : ℕ} {x₀ : PN k N}
    (hx₀_closed : IsClosed ({x₀} : Set (PN k N))) :
    ∃ res_k : (PN k N).Os x₀ →+* k,
      ∀ r : (PN k N).Os x₀,
        r - (show (PN k N).Os x₀ from (πPN k N).spStalk x₀ (res_k r)) ∈
          IsLocalRing.maximalIdeal ((PN k N).Os x₀) := by
  obtain ⟨i, hxi⟩ := PSpace.exists_mem_relChart (Sp k) x₀
  let Ui : (PN k N).Opens := PSpace.relChart (Sp k) i
  have hUi : IsAffineOpen Ui := PSpace.isAffineOpen_relChart (Sp k) i
  let Px : Ideal Γ(PN k N, Ui) := (hUi.primeIdealOf ⟨x₀, hxi⟩).asIdeal
  let e : MvPolynomial { l : Fin (N + 1) // l ≠ i } k ≃+* Γ(PN k N, Ui) :=
    PSpace.relChartSpecEquiv (CommRingCat.of k) i
  let Qx : Ideal (MvPolynomial { l : Fin (N + 1) // l ≠ i } k) := Px.comap e.toRingHom
  have hPx_max : Px.IsMaximal := by
    have hP_prime : Px.IsPrime := (hUi.primeIdealOf ⟨x₀, hxi⟩).isPrime
    refine Ideal.isMaximal_iff.mpr
      ⟨fun h1 => hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem Px h1 isUnit_one), fun M g hPM hgP hgM => ?_⟩
    by_contra h1
    have hMne : M ≠ ⊤ := fun htop => h1 (htop ▸ Submodule.mem_top)
    obtain ⟨N_id, hN_max, hM_le_N⟩ := Ideal.exists_le_maximal M hMne
    have hspec : (⟨Px, hP_prime⟩ : Spec Γ(PN k N, Ui)) ⤳ ⟨N_id, hN_max.isPrime⟩ :=
      (PrimeSpectrum.le_iff_specializes _ _).mp (hPM.trans hM_le_N)
    have hspec_x : x₀ ⤳ hUi.fromSpec ⟨N_id, hN_max.isPrime⟩ := by
      have h' := hspec.map hUi.fromSpec.continuous
      rwa [hUi.fromSpec_primeIdealOf ⟨x₀, hxi⟩] at h'
    have hx_eq : hUi.fromSpec ⟨N_id, hN_max.isPrime⟩ = x₀ :=
      Set.mem_singleton_iff.mp (hx₀_closed.closure_eq ▸ specializes_iff_mem_closure.mp hspec_x)
    have hPN : Px = N_id := congrArg PrimeSpectrum.asIdeal
      (hUi.fromSpec.injective ((hUi.fromSpec_primeIdealOf ⟨x₀, hxi⟩).trans hx_eq.symm))
    exact hgP (by rw [hPN]; exact hM_le_N hgM)
  have hQx_max : Qx.IsMaximal := Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective
  obtain ⟨a, ha⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k (I := Qx) hQx_max
  let evalA : Γ(PN k N, Ui) →+* k := (MvPolynomial.aeval a).toRingHom.comp e.symm.toRingHom
  let _ : Algebra Γ(PN k N, Ui) ((PN k N).Os x₀) := ((PN k N).germOs Ui x₀ hxi).toAlgebra
  have : IsLocalization Px.primeCompl ((PN k N).Os x₀) := hUi.isLocalization_stalk ⟨x₀, hxi⟩
  have hdisj : ∀ s : Px.primeCompl, IsUnit (evalA s.1) := by
    intro s
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 : e.symm s.1 ∈ Qx := by
      rw [ha, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simpa [evalA] using h0
    have h2 : e (e.symm s.1) = s.1 := e.apply_symm_apply s.1
    exact s.2 (h2 ▸ h1)
  refine ⟨IsLocalization.lift (M := Px.primeCompl) (g := evalA) hdisj, fun r => ?_⟩
  let evalStalk : (PN k N).Os x₀ →+* k := IsLocalization.lift (M := Px.primeCompl) (g := evalA) hdisj
  let c : k := evalStalk r
  let spc : (PN k N).Os x₀ := (πPN k N).spStalk x₀ c
  let r0 : (PN k N).Os x₀ := r - spc
  change r0 ∈ IsLocalRing.maximalIdeal ((PN k N).Os x₀)
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu_ev : IsUnit (evalStalk r0) := hu.map evalStalk
  have hev0 : evalStalk r0 = 0 := by
    change evalStalk (r - spc) = 0
    rw [map_sub]
    have hsp : evalStalk spc = c := by
      let cUi : Γ(PN k N, Ui) :=
        (πPN k N).appLE ⊤ Ui le_top ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)
      have hsp' : spc =
          (PN k N).germOs ((πPN k N) ⁻¹ᵁ ⊤) x₀ trivial
            ((πPN k N).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) :=
        spStalk_eq_germ_top k x₀ c
      have hgerm : (PN k N).germOs Ui x₀ hxi cUi = spc := by
        rw [hsp']
        exact (PN k N).germOs_res (homOfLE (le_top : Ui ≤ (πPN k N) ⁻¹ᵁ ⊤)) x₀ hxi _
      dsimp only [evalStalk]
      rw [← hgerm]
      change IsLocalization.lift hdisj (algebraMap Γ(PN k N, Ui) ((PN k N).Os x₀) cUi) = c
      rw [IsLocalization.lift_eq]
      change (MvPolynomial.aeval a) (e.symm cUi) = c
      have hcUi : e.symm cUi = MvPolynomial.C c := by
        apply e.injective
        rw [e.apply_symm_apply]
        exact (PSpace.relChartSpecEquiv_C (CommRingCat.of k) i c).symm
      rw [hcUi]
      simp
    rw [hsp, sub_self]
  exact hu_ev.ne_zero hev0

private def toKSubmodule {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Algebra k R] [Module k M] [IsScalarTower k R M] (S : Submodule R M) : Submodule k M where
  carrier := (S : Set M)
  add_mem' := S.add_mem
  zero_mem' := S.zero_mem
  smul_mem' := fun c _ hx => by rw [← algebraMap_smul R]; exact S.smul_mem _ hx

private instance instModKToK {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Algebra k R] [Module k M] [IsScalarTower k R M] (S : Submodule R M) :
    Module k (↥(toKSubmodule k S)) where
  smul c v := ⟨c • v.1, (toKSubmodule k S).smul_mem c v.2⟩
  one_smul v := Subtype.ext (one_smul k v.1)
  mul_smul a b v := Subtype.ext (mul_smul a b v.1)
  smul_zero a := Subtype.ext (smul_zero a)
  smul_add a v w := Subtype.ext (smul_add a v.1 w.1)
  add_smul a b v := Subtype.ext (add_smul a b v.1)
  zero_smul v := Subtype.ext (zero_smul k v.1)

/-- Pure Nakayama descending chain helper over a local `k`-algebra `R`:
if `M` is finitely generated over `R` and finite-dimensional over `k`, then `𝔪 ^ (finrank k M) • ⊤ = ⊥`. -/
private lemma pow_maximal_smul_top_eq_bot {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Algebra k R] [Module k M]
    [IsScalarTower k R M] [Module.Finite k M]
    (_hfg : (⊤ : Submodule R M).FG) :
    IsLocalRing.maximalIdeal R ^ (Module.finrank k M) • (⊤ : Submodule R M) = ⊥ := by
  let 𝔪 := IsLocalRing.maximalIdeal R
  let Mtop : Submodule R M := ⊤
  let Sk : ℕ → Submodule k M := fun n => toKSubmodule k (𝔪 ^ n • Mtop)
  have hstrict : ∀ n : ℕ, 𝔪 ^ n • Mtop ≠ ⊥ →
      ∀ j ≤ n, Module.finrank k (↥(Sk j)) + j ≤ Module.finrank k M := by
    intro n
    induction n with
    | zero =>
      intro _ j hj
      have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      rw [add_zero]
      exact Submodule.finrank_le (toKSubmodule k (𝔪 ^ 0 • Mtop))
    | succ n ih =>
      intro hne j hj
      have hprev_ne : 𝔪 ^ n • Mtop ≠ ⊥ := by
        intro hbot
        apply hne
        rw [pow_succ', mul_smul, hbot, Submodule.smul_bot]
      by_cases hjn : j ≤ n
      · exact ih hprev_ne j hjn
      · have hjeq : j = n + 1 := by omega
        subst hjeq
        have hle_sub : Sk (n + 1) ≤ Sk n := fun v hv => by
          have hv' : v ∈ 𝔪 • (𝔪 ^ n • Mtop) := by
            have h : v ∈ 𝔪 ^ (n + 1) • Mtop := hv
            rw [pow_succ', mul_smul] at h
            exact h
          exact (Submodule.smul_le_right : 𝔪 • (𝔪 ^ n • Mtop) ≤ 𝔪 ^ n • Mtop) hv'
        have hlt : Module.finrank k (↥(Sk (n + 1))) < Module.finrank k (↥(Sk n)) := by
          by_contra hge
          have heq : Module.finrank k (↥(Sk (n + 1))) = Module.finrank k (↥(Sk n)) := by
            have hle := Submodule.finrank_mono hle_sub
            omega
          have hsub_eq : Sk (n + 1) = Sk n :=
            Submodule.eq_of_le_of_finrank_eq hle_sub heq
          have hsub_R : 𝔪 ^ (n + 1) • Mtop = 𝔪 ^ n • Mtop := by
            ext v
            change v ∈ Sk (n + 1) ↔ v ∈ Sk n
            rw [hsub_eq]
          have hsmul_fg : (𝔪 ^ n • Mtop).FG := by
            obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := ↥(toKSubmodule k (𝔪 ^ n • Mtop)))
            have hmem_span : ∀ w ∈ Submodule.span k (s : Set ↥(toKSubmodule k (𝔪 ^ n • Mtop))),
                w.1 ∈ Submodule.span k (s.image Subtype.val : Set M) := fun w hw => by
              refine Submodule.span_induction (p := fun u _ =>
                u.1 ∈ Submodule.span k (s.image Subtype.val : Set M)) ?_ ?_ ?_ ?_ hw
              · intro a ha; exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val ha))
              · exact Submodule.zero_mem _
              · intro _ _ _ _ ih1 ih2; exact Submodule.add_mem _ ih1 ih2
              · intro c _ _ ih; exact Submodule.smul_mem _ c ih
            have ht_le : toKSubmodule k (𝔪 ^ n • Mtop) ≤ Submodule.span k (s.image Subtype.val : Set M) := by
              intro v hv
              have htop : (⟨v, hv⟩ : ↥(toKSubmodule k (𝔪 ^ n • Mtop))) ∈ Submodule.span k (s : Set _) := by
                rw [hs]; trivial
              exact hmem_span ⟨v, hv⟩ htop
            have ht_ge : Submodule.span k (s.image Subtype.val : Set M) ≤ toKSubmodule k (𝔪 ^ n • Mtop) := by
              rw [Submodule.span_le]
              intro v hv
              rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨w, _, rfl⟩
              exact w.2
            have ht : Submodule.span k (s.image Subtype.val : Set M) = toKSubmodule k (𝔪 ^ n • Mtop) :=
              le_antisymm ht_ge ht_le
            let t : Finset M := s.image Subtype.val
            refine ⟨t, le_antisymm ?_ ?_⟩
            · rw [Submodule.span_le]
              intro v hv
              exact (congrArg (fun T : Submodule k M => v ∈ T) ht).mp (Submodule.subset_span hv)
            · intro v hv
              have h1 : Submodule.span k (t : Set M) ≤
                  Submodule.restrictScalars k (Submodule.span R (t : Set M)) := by
                rw [Submodule.span_le]
                intro w hw; exact Submodule.subset_span hw
              rw [ht] at h1
              exact h1 hv
          have hjac := IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R)
          have hle_mul : 𝔪 ^ n • Mtop ≤ 𝔪 • (𝔪 ^ n • Mtop) := by
            intro v hv
            have hv' : v ∈ 𝔪 ^ (n + 1) • Mtop := hsub_R.symm ▸ hv
            rw [pow_succ', mul_smul] at hv'
            exact hv'
          have hbot := Submodule.eq_smul_of_le_smul_of_le_jacobson hsmul_fg hle_mul hjac
          rw [Submodule.bot_smul] at hbot
          exact hprev_ne hbot
        have ih0 := ih hprev_ne n le_rfl
        omega
  by_contra hne
  have h0 := hstrict (Module.finrank k M) hne (Module.finrank k M) le_rfl
  have hfr0 : Module.finrank k (↥(Sk (Module.finrank k M))) = 0 := by omega
  have hbot_k : Sk (Module.finrank k M) = ⊥ := Submodule.finrank_eq_zero.mp hfr0
  apply hne
  ext v
  change v ∈ Sk (Module.finrank k M) ↔ v ∈ (⊥ : Submodule R M)
  rw [hbot_k]
  rfl

/-- Helper: if `Q.FP` is supported on a finite set `pts` of closed points, then for each `x ∈ pts`
with `Nontrivial (Q x)`, `Q x` is finitely generated over `(PN k N).Os x` and killed by `𝔪_x ^ e`
for some `1 ≤ e ≤ finrank k (Q x)`. -/
private lemma exists_max_pow_kill_of_fp [IsAlgClosed k] {N : ℕ}
    {Q : ModSh.{0, 0, 0} (PN k N).𝒪} (hQ : Q.FP)
    (pts : Finset (PN k N)) (hSclosed : ∀ y ∈ pts, IsClosed ({y} : Set (PN k N)))
    (hsupp : ∀ x ∉ pts, Subsingleton (Q x))
    (x : PN k N) (_hx : x ∈ pts) (hnt : Nontrivial (Q x)) :
    (⊤ : Submodule ((PN k N).Os x) (Q x)).FG ∧
      ∃ e : ℕ, 1 ≤ e ∧ e ≤ Module.finrank k (Q x) ∧
        ∀ r ∈ IsLocalRing.maximalIdeal ((PN k N).Os x) ^ e, ∀ v : Q x, r • v = 0 := by
  have hfin : Module.Finite k (Q x) := finite_stalk_of_fp_finite_support k hQ pts hSclosed hsupp x
  have hfg : (⊤ : Submodule ((PN k N).Os x) (Q x)).FG := by
    obtain ⟨W, hW_aff, hxW, _⟩ := ModSh.exists_affine (Filter.univ_mem : (Set.univ : Set (PN k N)) ∈ 𝓝 x)
    have : IsNoetherianRing ((PN k N).𝒪.Sec W) := hW_aff.noetherian_sec
    have : IsNoetherian ((PN k N).𝒪.Sec W) (Q.Sec W) :=
      @isNoetherian_of_isNoetherianRing_of_finite ((PN k N).𝒪.Sec W) (Q.Sec W) _ _ _ ‹IsNoetherianRing _›
        (hQ.finite_sec hW_aff)
    obtain ⟨T, hT_fin, hT⟩ := Submodule.fg_def.mp
      (IsNoetherian.noetherian (⊤ : Submodule ((PN k N).𝒪.Sec W) (Q.Sec W)))
    let _ : Module ((PN k N).𝒪.Sec W) (Q x) := Q.germModule W ⟨x, hxW⟩
    have hlocQ : IsLocalizedModule ((hW_aff.affineData.toSpec ⟨x, hxW⟩).asIdeal.primeCompl)
        (Q.germLinear W ⟨x, hxW⟩) :=
      (ModSh.isBC_germ_iff hW_aff.affineData ⟨x, hxW⟩ (Q.germLinear W ⟨x, hxW⟩)).mp
        (hQ.qc.isBC_germ hW_aff x ⟨hxW⟩)
    let hT_img := hT_fin.image (fun sW => sW.app x ⟨hxW⟩)
    refine ⟨hT_img.toFinset, ?_⟩
    rw [eq_top_iff]
    intro w _
    obtain ⟨⟨sW, ⟨c, hc⟩⟩, hcf⟩ := hlocQ.surj w
    let _ : Algebra ((PN k N).𝒪.Sec W) ((PN k N).Os x) := ((PN k N).𝒪.germ W x ⟨hxW⟩).toAlgebra
    have : IsLocalization ((hW_aff.affineData.toSpec ⟨x, hxW⟩).asIdeal.primeCompl) ((PN k N).Os x) :=
      hW_aff.affineData.loc ⟨x, hxW⟩
    obtain ⟨cinv, hcinv⟩ := (IsLocalization.map_units
      (M := (hW_aff.affineData.toSpec ⟨x, hxW⟩).asIdeal.primeCompl) (S := (PN k N).Os x) ⟨c, hc⟩).exists_left_inv
    let gc : (PN k N).Os x := (PN k N).𝒪.germ W x ⟨hxW⟩ c
    have hcinv' : cinv * gc = 1 := hcinv
    have hw_eq : w = cinv • sW.app x ⟨hxW⟩ := by
      have h1 : gc • w = sW.app x ⟨hxW⟩ := hcf
      calc w = (cinv * gc) • w := by rw [hcinv', one_smul]
        _ = cinv • (gc • w) := mul_smul _ _ _
        _ = cinv • sW.app x ⟨hxW⟩ := by rw [h1]
    rw [hw_eq]
    refine Submodule.smul_mem _ cinv ?_
    have hsW_span : sW ∈ Submodule.span ((PN k N).𝒪.Sec W) T := by
      rw [hT]; trivial
    refine Submodule.span_induction (p := fun t0 _ => t0.app x ⟨hxW⟩ ∈
        Submodule.span ((PN k N).Os x) (hT_img.toFinset : Set (Q x))) ?_ ?_ ?_ ?_ hsW_span
    · intro t0 ht0
      exact Submodule.subset_span (Finset.mem_coe.mpr (hT_img.mem_toFinset.mpr (Set.mem_image_of_mem _ ht0)))
    · change (0 : Q.Sec W).app x ⟨hxW⟩ ∈ _
      rw [Sheets.Hom.zero_app]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      change (a + b).app x ⟨hxW⟩ ∈ _
      rw [Sheets.Hom.add_app]
      exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      change (r • a).app x ⟨hxW⟩ ∈ _
      rw [Sheets.Hom.smul_app]
      exact Submodule.smul_mem _ _ ha
  refine ⟨hfg, ?_⟩
  let _ : Algebra k ((PN k N).Os x) := ((πPN k N).spStalk x).toAlgebra
  have : IsScalarTower k ((PN k N).Os x) (Q x) := ⟨fun c r v => by
    change (algebraMap k ((PN k N).Os x) c * r) • v = algebraMap k ((PN k N).Os x) c • (r • v)
    exact mul_smul _ _ _⟩
  have hchain_eq_bot : IsLocalRing.maximalIdeal ((PN k N).Os x) ^ (Module.finrank k (Q x)) •
      (⊤ : Submodule ((PN k N).Os x) (Q x)) = ⊥ :=
    pow_maximal_smul_top_eq_bot (k := k) hfg
  have hfr_pos : 1 ≤ Module.finrank k (Q x) := by
    by_contra h0
    have hfr0 : Module.finrank k (Q x) = 0 := by omega
    have hsub : Subsingleton (Q x) := Module.finrank_zero_iff.mp hfr0
    obtain ⟨a, b, hab⟩ := hnt
    exact hab (Subsingleton.elim a b)
  exact ⟨Module.finrank k (Q x), hfr_pos, le_rfl, fun r hr v => by
    have hmem : r • v ∈ IsLocalRing.maximalIdeal ((PN k N).Os x) ^ (Module.finrank k (Q x)) •
        (⊤ : Submodule ((PN k N).Os x) (Q x)) :=
      Submodule.smul_mem_smul hr Submodule.mem_top
    rw [hchain_eq_bot, Submodule.mem_bot] at hmem
    exact hmem⟩

/-- Given a finite set of stalk targets `v : ∀ x : pts, Q x.1` for a 0-dimensional `Q.FP`,
glue them into a global section `s : Q.Sections` with `s.app x.1 () = v x` for every `x : pts`. -/
private lemma glue_stalks_of_fp {N : ℕ}
    {Q : ModSh.{0, 0, 0} (PN k N).𝒪}
    (pts : Finset (PN k N)) (hSclosed : ∀ y ∈ pts, IsClosed ({y} : Set (PN k N)))
    (hsupp : ∀ x ∉ pts, Subsingleton (Q x))
    (v : ∀ x : pts, Q x.1) :
    ∃ s : Q.Sections, ∀ x : pts, s.app x.1 () = v x := by
  classical
  have hEr_cl : ∀ y : pts, IsClosed ((pts.erase y.1 : Finset (PN k N)) : Set (PN k N)) := fun y =>
    isClosed_finset (pts.erase y.1) fun z hz => hSclosed z (Finset.mem_of_mem_erase hz)
  have hsec_y : ∀ y : pts, ∃ W : (PN k N).Opens,
      ∃ hyW : y.1 ∈ W, ∃ sW : Q.Sec W,
        (∀ z (hz : z ∈ W), sW.app z ⟨hz⟩ = if h : z ∈ pts then v ⟨z, h⟩ else (0 : Q z)) := by
    intro y
    let UEr : (PN k N).Opens := ⟨((pts.erase y.1 : Finset (PN k N)) : Set (PN k N))ᶜ, (hEr_cl y).isOpen_compl⟩
    obtain ⟨V0, hyV0, rV0, hrV0, heqV0⟩ := Q.sheets.exists_good (v y)
    let W : (PN k N).Opens := V0 ⊓ UEr
    have hyW : y.1 ∈ W := ⟨hyV0.down, by simp [UEr]⟩
    refine ⟨W, hyW, Sheets.mkSec Q.sheets (fun z hz => rV0 z ⟨hz.down.1⟩) (hrV0.res (homOfLE inf_le_left)), fun z hz => ?_⟩
    split_ifs with hzpts
    · have hzy : z = y.1 := by
        by_contra hne
        exact hz.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hzpts⟩))
      subst hzy
      exact heqV0
    · exact @Subsingleton.elim (Q z) (hsupp z hzpts) _ 0
  choose W hW sW hsW using hsec_y
  have hmem_sup : ∀ {T : Finset pts} {z : PN k N},
      z ∈ (T.sup W : (PN k N).Opens) → ∃ y : pts, z ∈ W y := by
    intro T
    induction T using Finset.induction with
    | empty => intro z hz; simp at hz
    | @insert b t hb ih =>
      intro z hz; rw [Finset.sup_insert] at hz
      rcases hz with hzb | hzt
      · exact ⟨b, hzb⟩
      · exact ih hzt
  let Wcov : (PN k N).Opens := Finset.univ.sup W
  let fam_cov : (TopSite (PN k N)).Fam Q Wcov := fun z hz =>
    (sW (hmem_sup hz.down).choose).app z ⟨(hmem_sup hz.down).choose_spec⟩
  have hW_le_cov : ∀ y : pts, W y ≤ Wcov := fun y =>
    Finset.le_sup (f := W) (Finset.mem_univ y)
  have hfam_cov_good : Q.sheets.Good (U := Wcov) fam_cov := by
    refine Q.sheets.locality fun p hp => ?_
    obtain ⟨y, hpy⟩ := hmem_sup hp.down
    refine ⟨W y, ⟨hpy⟩, homOfLE (hW_le_cov y), rfl, ?_⟩
    have hEq : (fun q (z : (TopSite (PN k N)).ptOver (W y) q) =>
        fam_cov q ((TopSite (PN k N)).map (homOfLE (hW_le_cov y)) q z)) =
        (fun q z => (sW y).app q z) := by
      funext q z
      dsimp only [fam_cov]
      have h1 := hsW y q z.down
      have h2 := hsW (hmem_sup (hW_le_cov y z.down)).choose q (hmem_sup (hW_le_cov y z.down)).choose_spec
      exact h2.trans h1.symm
    rw [hEq]
    exact (sW y).map (U := W y) (s := fun _ z => z) ((TopSite (PN k N)).chart_good_id (W y))
  let fam : (TopSite (PN k N)).Fam Q ⊤ := fun p _ =>
    if h : p ∈ pts then v ⟨p, h⟩ else (0 : Q p)
  have hgood : Q.sheets.Good (U := ⊤) fam := by
    refine Q.sheets.locality fun p _ => ?_
    by_cases hpS : p ∈ pts
    · refine ⟨Wcov, ⟨hW_le_cov ⟨p, hpS⟩ (hW ⟨p, hpS⟩)⟩, homOfLE le_top, rfl, ?_⟩
      have hEq : (fun q (z : (TopSite (PN k N)).ptOver Wcov q) =>
          fam q ((TopSite (PN k N)).map (homOfLE le_top) q z)) = fam_cov := by
        funext q z
        obtain ⟨y, hqy⟩ := hmem_sup z.down
        have h1 := hsW y q hqy
        dsimp only [fam_cov]
        have h2 := hsW (hmem_sup z.down).choose q (hmem_sup z.down).choose_spec
        change (if h : q ∈ pts then v ⟨q, h⟩ else (0 : Q q)) = _
        rw [← h2]
      rw [hEq]
      exact hfam_cov_good
    · refine ⟨⟨(pts : Set (PN k N))ᶜ, (isClosed_finset pts hSclosed).isOpen_compl⟩, ⟨hpS⟩,
        homOfLE le_top, rfl, ?_⟩
      have hEq : (fun q (z : (TopSite (PN k N)).ptOver ⟨(pts : Set (PN k N))ᶜ, (isClosed_finset pts hSclosed).isOpen_compl⟩ q) =>
          fam q ((TopSite (PN k N)).map (homOfLE le_top) q z)) = 0 := by
        funext q z
        change (if h : q ∈ pts then v ⟨q, h⟩ else (0 : Q q)) = 0
        have hqnot : q ∉ pts := z.down
        simp [hqnot]
      rw [hEq]
      exact Q.sheets.good_zero _
  exact ⟨{ app := fun p _ => fam p ⟨trivial⟩
           map := fun U _ _ => (hgood.res (homOfLE (le_top : U ≤ ⊤))) },
         fun x => by
           change (if h : x.1 ∈ pts then v ⟨x.1, h⟩ else (0 : Q x.1)) = v x
           simp [x.2]⟩

/-- Helper: evaluating the section of `O(1)^d` attached to a homogeneous degree-`deg` polynomial `p`. -/
private lemma powModVal_sectionOfReg_poly {N deg : ℕ}
    (p : MvPolynomial (Fin (N + 1)) k) (hp : p.IsHomogeneous deg) (z : PN k N) :
    powModVal k (deg : ℤ) ((PSpace.relO1 (Sp k) (Fin (N + 1)) ^ deg).sectionOfReg (PSpace.poly p) (PSpace.reg_poly hp)) z =
      MvPolynomial.eval₂Hom ((πPN k N).spStalk z) (fun i => PSpace.relX (Sp k) i z) p := by
  have h1 : powModVal k (deg : ℤ) ((PSpace.relO1 (Sp k) (Fin (N + 1)) ^ deg).sectionOfReg (PSpace.poly p) (PSpace.reg_poly hp)) z =
      PSpace.poly p z := by
    simp [powModVal, LineBundle.sectionOfReg, Sheets.mkGlobal]
  rw [h1]
  have hpoly : ∀ q : MvPolynomial (Fin (N + 1)) k,
      ((πPN k N).polyRaw (PSpace.relX (Sp k)) q) z =
        MvPolynomial.eval₂Hom ((πPN k N).spStalk z) (fun i => PSpace.relX (Sp k) i z) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [Scheme.Hom.polyRaw_C, MvPolynomial.eval₂Hom_C]
      rfl
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, Pi.add_apply, map_add, ih₁, ih₂]
    | mul_X p₁ i ih =>
      rw [map_mul, Pi.mul_apply, map_mul, ih, Scheme.Hom.polyRaw_X, MvPolynomial.eval₂Hom_X']
  exact hpoly p

/-- Helper: given a homogeneous polynomial `p : MvPolynomial (Fin (N + 1)) k` of degree `d`,
`PSpace.poly p` gives a global section of `(O1N k N).powMod (d : ℤ)` whose stalk value at `z`
equals `MvPolynomial.eval₂Hom ((πPN k N).spStalk z) (fun i => PSpace.relX (Sp k) i z) p`. -/
private lemma exists_powModSec_of_hom {N d : ℕ}
    (p : MvPolynomial (Fin (N + 1)) k) (hp : p.IsHomogeneous d) :
    ∃ u : ((O1N k N).powMod (d : ℤ)).Sections,
      ∀ z : PN k N,
        powModVal k (d : ℤ) u z =
          MvPolynomial.eval₂Hom ((πPN k N).spStalk z) (fun i => PSpace.relX (Sp k) i z) p :=
  ⟨(PSpace.relO1 (Sp k) (Fin (N + 1)) ^ d).sectionOfReg (PSpace.poly p) (PSpace.reg_poly hp),
    fun z => powModVal_sectionOfReg_poly k p hp z⟩

/-- Any degree-1 homogeneous polynomial in `MvPolynomial (Fin (N + 1)) k` is a linear combination of `X i`. -/
private lemma isHomogeneous_one_eq_sum {N : ℕ} {p : MvPolynomial (Fin (N + 1)) k}
    (hp : p.IsHomogeneous 1) :
    p = ∑ i : Fin (N + 1), MvPolynomial.C (MvPolynomial.coeff (Finsupp.single i 1) p) * MvPolynomial.X i := by
  classical
  have hsub : p.support ⊆ Finset.univ.image (fun i : Fin (N + 1) => Finsupp.single i 1) := by
    intro d0 hd0
    have hdeg : d0.sum (fun _ e => e) = 1 := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hd0)
    have hsum : ∑ i : Fin (N + 1), d0 i = 1 := by
      have := Finsupp.sum_fintype d0 (fun _ e => e) (fun _ => rfl)
      omega
    have hex : ∃ i : Fin (N + 1), d0 i ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hsum
    obtain ⟨i, hi⟩ := hex
    have hother : ∀ j : Fin (N + 1), j ≠ i → d0 j = 0 := fun j hji => by
      by_contra hne
      have h1 : d0 i + d0 j ≤ ∑ l : Fin (N + 1), d0 l := by
        have hsub2 : ({i, j} : Finset (Fin (N + 1))) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset (f := d0) hsub2
        rwa [Finset.sum_pair hji.symm] at this
      omega
    rw [Finset.mem_image]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji
      rw [Finsupp.single_eq_same]
      have h1 : d0 j = ∑ l : Fin (N + 1), d0 l := by
        rw [Finset.sum_eq_single j]
        · intro l _ hlj; exact hother l hlj
        · intro h; exact (h (Finset.mem_univ j)).elim
      omega
    · simp only [Finsupp.single_apply, Ne.symm hji, ite_false]
      exact (hother j hji).symm
  conv_lhs => rw [p.as_sum]
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun i _ j _ hij => by
      have h1 := congrArg (fun f : Fin (N + 1) →₀ ℕ => f i) hij
      by_contra hne
      simp [Ne.symm hne] at h1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [MvPolynomial.monomial_eq, Finsupp.prod_single_index]
  · intro d0 _ hd0
    rw [MvPolynomial.notMem_support_iff.mp hd0, map_zero]

/-- Helper: for any two distinct closed points `x ≠ y` in `PN k N` (`[IsAlgClosed k]`),
there exists a homogeneous linear polynomial `L : MvPolynomial (Fin (N + 1)) k` of degree `1`
whose section value `powModVal k 1 (sec L)` lies in `𝔪_y` at `y` and is a unit at `x`. -/
private lemma exists_hom_linear_sep [IsAlgClosed k] {N : ℕ} {x y : PN k N}
    (hx : IsClosed ({x} : Set (PN k N))) (hy : IsClosed ({y} : Set (PN k N))) (hxy : x ≠ y) :
    ∃ (L : MvPolynomial (Fin (N + 1)) k) (hL : L.IsHomogeneous 1),
      powModVal k 1 ((O1N k N ^ (1 : ℤ)).sectionOfReg (PSpace.poly L) (PSpace.reg_poly hL)) y ∈
        IsLocalRing.maximalIdeal ((PN k N).Os y) ∧
      IsUnit (powModVal k 1 ((O1N k N ^ (1 : ℤ)).sectionOfReg (PSpace.poly L) (PSpace.reg_poly hL)) x) := by
  obtain ⟨ix, hix⟩ := PSpace.exists_mem_relChart (Sp k) x
  have hix_u : IsUnit (PSpace.relX (Sp k) ix x) := (PSpace.isUnit_relX (Sp k) ix x).mpr hix
  by_cases hy_ix : y ∈ PSpace.relChart (Sp k) ix
  swap
  · have hnu_y : ¬ IsUnit (PSpace.relX (Sp k) ix y) := fun hu => hy_ix ((PSpace.isUnit_relX (Sp k) ix y).mp hu)
    refine ⟨(MvPolynomial.X ix : MvPolynomial (Fin (N + 1)) k), MvPolynomial.isHomogeneous_X k ix, ?_, ?_⟩
    · change powModVal k ((1 : ℕ) : ℤ) ((PSpace.relO1 (Sp k) (Fin (N + 1)) ^ (1 : ℕ)).sectionOfReg (PSpace.poly (MvPolynomial.X ix : MvPolynomial (Fin (N + 1)) k)) (PSpace.reg_poly (MvPolynomial.isHomogeneous_X k ix))) y ∈ _
      rw [powModVal_sectionOfReg_poly k (MvPolynomial.X ix : MvPolynomial (Fin (N + 1)) k) (MvPolynomial.isHomogeneous_X k ix) y]
      rw [MvPolynomial.eval₂Hom_X']
      exact (IsLocalRing.mem_maximalIdeal _).mpr hnu_y
    · change IsUnit (powModVal k ((1 : ℕ) : ℤ) ((PSpace.relO1 (Sp k) (Fin (N + 1)) ^ (1 : ℕ)).sectionOfReg (PSpace.poly (MvPolynomial.X ix : MvPolynomial (Fin (N + 1)) k)) (PSpace.reg_poly (MvPolynomial.isHomogeneous_X k ix))) x)
      rw [powModVal_sectionOfReg_poly k (MvPolynomial.X ix : MvPolynomial (Fin (N + 1)) k) (MvPolynomial.isHomogeneous_X k ix) x]
      rw [MvPolynomial.eval₂Hom_X']
      exact hix_u
  let Ui : (PN k N).Opens := PSpace.relChart (Sp k) ix
  have hUi : IsAffineOpen Ui := PSpace.isAffineOpen_relChart (Sp k) ix
  let e : MvPolynomial { l : Fin (N + 1) // l ≠ ix } k ≃+* Γ(PN k N, Ui) :=
    PSpace.relChartSpecEquiv (CommRingCat.of k) ix
  obtain ⟨rx, hrx⟩ := exists_residue_retraction_2 k hx
  obtain ⟨ry, hry⟩ := exists_residue_retraction_2 k hy
  let spx : k →+* (PN k N).Os x := (πPN k N).spStalk x
  let spy : k →+* (PN k N).Os y := (πPN k N).spStalk y
  let ev_x : MvPolynomial { l : Fin (N + 1) // l ≠ ix } k →+* k :=
    (rx.comp ((PN k N).germOs Ui x hix)).comp e.toRingHom
  let ev_y : MvPolynomial { l : Fin (N + 1) // l ≠ ix } k →+* k :=
    (ry.comp ((PN k N).germOs Ui y hy_ix)).comp e.toRingHom
  have hev_ne : ev_x ≠ ev_y := by
    intro hev_eq
    let Px : Ideal Γ(PN k N, Ui) := (hUi.primeIdealOf ⟨x, hix⟩).asIdeal
    let Py : Ideal Γ(PN k N, Ui) := (hUi.primeIdealOf ⟨y, hy_ix⟩).asIdeal
    have hmax_of_cl : ∀ (z : PN k N) (hz : z ∈ Ui), IsClosed ({z} : Set (PN k N)) →
        (hUi.primeIdealOf ⟨z, hz⟩).asIdeal.IsMaximal := fun z hz hz_cl => by
      refine Ideal.isMaximal_iff.mpr
        ⟨fun h1 => (hUi.primeIdealOf ⟨z, hz⟩).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),
          fun M g hPM hgP hgM => ?_⟩
      by_contra h1
      obtain ⟨N_id, hN_max, hM_le_N⟩ := Ideal.exists_le_maximal M (fun htop => h1 (htop ▸ Submodule.mem_top))
      have hspec : (⟨(hUi.primeIdealOf ⟨z, hz⟩).asIdeal, (hUi.primeIdealOf ⟨z, hz⟩).isPrime⟩ : Spec Γ(PN k N, Ui)) ⤳
          ⟨N_id, hN_max.isPrime⟩ :=
        (PrimeSpectrum.le_iff_specializes _ _).mp (hPM.trans hM_le_N)
      have hspec_z : z ⤳ hUi.fromSpec ⟨N_id, hN_max.isPrime⟩ := by
        have h' := hspec.map hUi.fromSpec.continuous
        rwa [hUi.fromSpec_primeIdealOf ⟨z, hz⟩] at h'
      have hz_eq := Set.mem_singleton_iff.mp (hz_cl.closure_eq ▸ specializes_iff_mem_closure.mp hspec_z)
      exact hgP (by rw [congrArg PrimeSpectrum.asIdeal
        (hUi.fromSpec.injective ((hUi.fromSpec_primeIdealOf ⟨z, hz⟩).trans hz_eq.symm))]; exact hM_le_N hgM)
    have hQx_max : (Px.comap e.toRingHom).IsMaximal := by
      have := hmax_of_cl x hix hx
      exact Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective
    have hQy_max : (Py.comap e.toRingHom).IsMaximal := by
      have := hmax_of_cl y hy_ix hy
      exact Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective
    obtain ⟨ax, hax⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k (I := Px.comap e.toRingHom) hQx_max
    obtain ⟨ay, hay⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k (I := Py.comap e.toRingHom) hQy_max
    have hrx_eval : ∀ (z : PN k N) (hz : z ∈ Ui) (rz : (PN k N).Os z →+* k)
        (az : { l : Fin (N + 1) // l ≠ ix } → k),
        (∀ r : (PN k N).Os z, r - (show (PN k N).Os z from (πPN k N).spStalk z (rz r)) ∈
          IsLocalRing.maximalIdeal ((PN k N).Os z)) →
        (hUi.primeIdealOf ⟨z, hz⟩).asIdeal.comap e.toRingHom = MvPolynomial.vanishingIdeal k {az} →
        ∀ p : MvPolynomial { l : Fin (N + 1) // l ≠ ix } k,
          rz ((PN k N).germOs Ui z hz (e p)) = MvPolynomial.aeval az p := by
      intro z hz rz az hrz haz
      let Pz : Ideal Γ(PN k N, Ui) := (hUi.primeIdealOf ⟨z, hz⟩).asIdeal
      let spz : k →+* (PN k N).Os z := (πPN k N).spStalk z
      let evalAz : Γ(PN k N, Ui) →+* k := (MvPolynomial.aeval az).toRingHom.comp e.symm.toRingHom
      let _ : Algebra Γ(PN k N, Ui) ((PN k N).Os z) := ((PN k N).germOs Ui z hz).toAlgebra
      have : IsLocalization Pz.primeCompl ((PN k N).Os z) := hUi.isLocalization_stalk ⟨z, hz⟩
      have hadd_one_u : ∀ m : (PN k N).Os z, m ∈ IsLocalRing.maximalIdeal ((PN k N).Os z) →
          IsUnit (1 + m) := fun m hm => by
        by_contra hnu
        have hm1 : (1 : (PN k N).Os z) + m ∈ IsLocalRing.maximalIdeal ((PN k N).Os z) :=
          (IsLocalRing.mem_maximalIdeal _).mpr hnu
        have h1 : (1 : (PN k N).Os z) ∈ IsLocalRing.maximalIdeal ((PN k N).Os z) := by
          have := (IsLocalRing.maximalIdeal ((PN k N).Os z)).add_mem hm1
            ((IsLocalRing.maximalIdeal ((PN k N).Os z)).neg_mem hm)
          simp at this
        exact (IsLocalRing.mem_maximalIdeal _).mp h1 isUnit_one
      have hrz_kills_max : ∀ r : (PN k N).Os z, r ∈ IsLocalRing.maximalIdeal ((PN k N).Os z) → rz r = 0 := by
        intro r hr
        by_contra hne
        have hcu : IsUnit (spz (rz r)) := by
          have hprod : spz (rz r) * spz (rz r)⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hne, map_one]
          exact isUnit_iff_exists_inv.mpr ⟨_, hprod⟩
        let u0 : ((PN k N).Os z)ˣ := hcu.unit
        have hu0 : (u0 : (PN k N).Os z) = spz (rz r) := hcu.unit_spec
        let m0 : (PN k N).Os z := r - spz (rz r)
        have hm0 : m0 ∈ IsLocalRing.maximalIdeal ((PN k N).Os z) := hrz r
        have hu_add : IsUnit (spz (rz r) + m0) := by
          have h1 : IsUnit (1 + u0⁻¹.val * m0) :=
            hadd_one_u (u0⁻¹.val * m0) (Ideal.mul_mem_left _ _ hm0)
          have h2 : spz (rz r) + m0 = spz (rz r) * (1 + u0⁻¹.val * m0) := by
            rw [← hu0, mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
          rw [h2]
          exact IsUnit.mul hcu h1
        have hr_eq : r = spz (rz r) + m0 := by dsimp only [m0]; ring
        rw [hr_eq] at hr
        exact (IsLocalRing.mem_maximalIdeal _).mp hr hu_add
      have hrz_eq_eval : ∀ f : Γ(PN k N, Ui), rz ((PN k N).germOs Ui z hz f) = evalAz f := by
        intro f
        have hmemPz : f - e (MvPolynomial.C (evalAz f)) ∈ Pz := by
          have h1 : e.symm (f - e (MvPolynomial.C (evalAz f))) ∈ Pz.comap e.toRingHom := by
            rw [haz, MvPolynomial.mem_vanishingIdeal_singleton_iff]
            simp [evalAz]
          simpa [Ideal.mem_comap] using h1
        have hmap_le : Ideal.map (algebraMap Γ(PN k N, Ui) ((PN k N).Os z)) Pz ≤
            IsLocalRing.maximalIdeal ((PN k N).Os z) := by
          intro z0 hz0
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          have hne_top : Ideal.map (algebraMap Γ(PN k N, Ui) ((PN k N).Os z)) Pz ≠ ⊤ := by
            intro htop
            have h1 : (1 : (PN k N).Os z) ∈ Ideal.map (algebraMap Γ(PN k N, Ui) ((PN k N).Os z)) Pz :=
              htop ▸ Submodule.mem_top
            have hclear : ∀ w ∈ Ideal.map (algebraMap Γ(PN k N, Ui) ((PN k N).Os z)) Pz,
                ∃ s ∈ Pz.primeCompl, ∃ a ∈ Pz,
                  w * algebraMap Γ(PN k N, Ui) ((PN k N).Os z) s =
                    algebraMap Γ(PN k N, Ui) ((PN k N).Os z) a := fun w hw => by
              refine Submodule.span_induction (p := fun w _ =>
                  ∃ s ∈ Pz.primeCompl, ∃ a ∈ Pz,
                    w * algebraMap Γ(PN k N, Ui) ((PN k N).Os z) s =
                      algebraMap Γ(PN k N, Ui) ((PN k N).Os z) a) ?_ ?_ ?_ ?_ hw
              · rintro _ ⟨a, ha, rfl⟩
                exact ⟨1, Pz.primeCompl.one_mem, a, ha, by rw [map_one, mul_one]⟩
              · exact ⟨1, Pz.primeCompl.one_mem, 0, Pz.zero_mem, by rw [zero_mul, map_zero]⟩
              · rintro w₁ w₂ _ _ ⟨s₁, hs₁, a₁, ha₁, eq₁⟩ ⟨s₂, hs₂, a₂, ha₂, eq₂⟩
                refine ⟨s₁ * s₂, Pz.primeCompl.mul_mem hs₁ hs₂, a₁ * s₂ + a₂ * s₁,
                  Pz.add_mem (Ideal.mul_mem_right _ Pz ha₁) (Ideal.mul_mem_right _ Pz ha₂), ?_⟩
                calc (w₁ + w₂) * algebraMap Γ(PN k N, Ui) ((PN k N).Os z) (s₁ * s₂)
                    = (w₁ * algebraMap Γ(PN k N, Ui) ((PN k N).Os z) s₁) *
                        algebraMap Γ(PN k N, Ui) ((PN k N).Os z) s₂ +
                      (w₂ * algebraMap Γ(PN k N, Ui) ((PN k N).Os z) s₂) *
                        algebraMap Γ(PN k N, Ui) ((PN k N).Os z) s₁ := by rw [map_mul]; ring
                  _ = algebraMap Γ(PN k N, Ui) ((PN k N).Os z) (a₁ * s₂ + a₂ * s₁) := by
                        rw [eq₁, eq₂, map_add, map_mul, map_mul]
              · rintro c w _ ⟨s, hs, a, ha, eqw⟩
                obtain ⟨⟨b0, sc⟩, hbc⟩ := IsLocalization.surj Pz.primeCompl c
                refine ⟨s * sc.1, Pz.primeCompl.mul_mem hs sc.2, b0 * a, Ideal.mul_mem_left _ b0 ha, ?_⟩
                calc (c • w) * algebraMap Γ(PN k N, Ui) ((PN k N).Os z) (s * sc.1)
                    = (c * algebraMap Γ(PN k N, Ui) ((PN k N).Os z) sc.1) *
                        (w * algebraMap Γ(PN k N, Ui) ((PN k N).Os z) s) := by rw [smul_eq_mul, map_mul]; ring
                  _ = algebraMap Γ(PN k N, Ui) ((PN k N).Os z) (b0 * a) := by rw [hbc, eqw, map_mul]
            obtain ⟨s, hs, a, ha, heq⟩ := hclear 1 h1
            rw [one_mul] at heq
            obtain ⟨t0, ht0⟩ := (IsLocalization.eq_iff_exists Pz.primeCompl (S := (PN k N).Os z)).mp heq
            have hts : t0.1 * s ∈ Pz := by
              have : t0.1 * s = t0.1 * a := by simpa [mul_one] using ht0
              rw [this]; exact Ideal.mul_mem_left _ t0.1 ha
            rcases (hUi.primeIdealOf ⟨z, hz⟩).isPrime.mem_or_mem hts with htP | hsP
            · exact (t0.2 htP).elim
            · exact hs hsP
          exact hne_top (Ideal.eq_top_of_isUnit_mem _ hz0 hu)
        have hgerm_max : (PN k N).germOs Ui z hz (f - e (MvPolynomial.C (evalAz f))) ∈
            IsLocalRing.maximalIdeal ((PN k N).Os z) :=
          hmap_le (Ideal.mem_map_of_mem _ hmemPz)
        have hsp_ev : rz ((PN k N).germOs Ui z hz (e (MvPolynomial.C (evalAz f)))) = evalAz f := by
          have h1 : rz ((PN k N).germOs Ui z hz (e (MvPolynomial.C (evalAz f)))) =
              rz (spz (evalAz f)) := by
            congr 1
            dsimp only [e]
            rw [PSpace.relChartSpecEquiv_C]
            change (PN k N).germOs Ui z hz
              ((πPN k N).appLE ⊤ Ui le_top ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (evalAz f))) =
              spz (evalAz f)
            have h2 : (PN k N).germOs ((πPN k N) ⁻¹ᵁ ⊤) z trivial
                ((πPN k N).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv (evalAz f))) =
                spz (evalAz f) :=
              (spStalk_eq_germ_top k z (evalAz f)).symm
            rw [← h2]
            exact (PN k N).germOs_res (homOfLE (le_top : Ui ≤ (πPN k N) ⁻¹ᵁ ⊤)) z hz _
          rw [h1]
          by_contra hne
          have hcu : IsUnit (evalAz f - rz (spz (evalAz f))) :=
            isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))
          have hcu_os : IsUnit (spz (evalAz f - rz (spz (evalAz f)))) := hcu.map spz
          have hdiff : spz (evalAz f) - spz (rz (spz (evalAz f))) ∈ IsLocalRing.maximalIdeal ((PN k N).Os z) :=
            hrz (spz (evalAz f))
          have hdiff' : spz (evalAz f - rz (spz (evalAz f))) ∈ IsLocalRing.maximalIdeal ((PN k N).Os z) := by
            rwa [← map_sub] at hdiff
          exact (IsLocalRing.mem_maximalIdeal _).mp hdiff' hcu_os
        have h0 := hrz_kills_max _ hgerm_max
        rw [map_sub, map_sub, hsp_ev, sub_eq_zero] at h0
        exact h0
      intro p
      refine (hrz_eq_eval (e p)).trans ?_
      change (MvPolynomial.aeval az) (e.symm (e p)) = MvPolynomial.aeval az p
      rw [e.symm_apply_apply]
    have hQxy : Px.comap e.toRingHom = Py.comap e.toRingHom := by
      dsimp only [Px, Py]
      rw [hax, hay]
      have hax_eq_ay : ax = ay := by
        funext j
        have h1 : ax j = ev_x (MvPolynomial.X j) := by
          simp only [ev_x, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
          rw [hrx_eval x hix rx ax hrx hax]; simp
        have h2 : ay j = ev_y (MvPolynomial.X j) := by
          simp only [ev_y, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
          rw [hrx_eval y hy_ix ry ay hry hay]; simp
        rw [h1, h2, hev_eq]
      rw [hax_eq_ay]
    have hPeq : Px = Py := by
      have h1 := congrArg (Ideal.map e.toRingHom) hQxy
      rw [Ideal.map_comap_of_surjective e.toRingHom e.surjective,
          Ideal.map_comap_of_surjective e.toRingHom e.surjective] at h1
      exact h1
    have hx_eq : x = y := by
      have h1 := congrArg hUi.fromSpec (PrimeSpectrum.ext hPeq)
      rwa [hUi.fromSpec_primeIdealOf ⟨x, hix⟩, hUi.fromSpec_primeIdealOf ⟨y, hy_ix⟩] at h1
    exact hxy hx_eq
  have hex_j : ∃ j : { l : Fin (N + 1) // l ≠ ix }, ev_x (MvPolynomial.X j) ≠ ev_y (MvPolynomial.X j) := by
    by_contra hall
    push Not at hall
    apply hev_ne
    apply MvPolynomial.ringHom_ext
    · intro c
      have hevC : ∀ (z : PN k N) (hz : z ∈ Ui) (r0 : (PN k N).Os z →+* k),
          (∀ r : (PN k N).Os z, r - (show (PN k N).Os z from (πPN k N).spStalk z (r0 r)) ∈
            IsLocalRing.maximalIdeal ((PN k N).Os z)) →
          r0 ((PN k N).germOs Ui z hz (e (MvPolynomial.C c))) = c := by
        intro z hz r0 hr0
        let spz : k →+* (PN k N).Os z := (πPN k N).spStalk z
        have hsp' : (PN k N).germOs Ui z hz (e (MvPolynomial.C c)) = spz c := by
          dsimp only [e]
          rw [PSpace.relChartSpecEquiv_C]
          change (PN k N).germOs Ui z hz
            ((πPN k N).appLE ⊤ Ui le_top ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) = spz c
          have h2 : (PN k N).germOs ((πPN k N) ⁻¹ᵁ ⊤) z trivial
              ((πPN k N).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) = spz c :=
            (spStalk_eq_germ_top k z c).symm
          rw [← h2]
          exact (PN k N).germOs_res (homOfLE (le_top : Ui ≤ (πPN k N) ⁻¹ᵁ ⊤)) z hz _
        rw [hsp']
        by_contra hne
        have hcu : IsUnit (c - r0 (spz c)) :=
          isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))
        have hcu_os : IsUnit (spz (c - r0 (spz c))) := hcu.map spz
        have hdiff : spz c - spz (r0 (spz c)) ∈ IsLocalRing.maximalIdeal ((PN k N).Os z) :=
          hr0 (spz c)
        have hdiff' : spz (c - r0 (spz c)) ∈ IsLocalRing.maximalIdeal ((PN k N).Os z) := by
          rwa [← map_sub] at hdiff
        exact (IsLocalRing.mem_maximalIdeal _).mp hdiff' hcu_os
      exact (hevC x hix rx hrx).trans (hevC y hy_ix ry hry).symm
    · exact hall
  obtain ⟨j, hj⟩ := hex_j
  let L : MvPolynomial (Fin (N + 1)) k :=
    MvPolynomial.X j.1 - MvPolynomial.C (ev_y (MvPolynomial.X j)) * MvPolynomial.X ix
  have hL_hom : L.IsHomogeneous 1 := by
    refine (MvPolynomial.isHomogeneous_X k j.1).sub ?_
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (N + 1)) (ev_y (MvPolynomial.X j))).mul
      (MvPolynomial.isHomogeneous_X k ix)
  have heval_L : ∀ (z : PN k N) (hz : z ∈ Ui),
      powModVal k 1 ((O1N k N ^ (1 : ℤ)).sectionOfReg (PSpace.poly L) (PSpace.reg_poly hL_hom)) z =
        ((show (PN k N).Os z from (PN k N).germOs Ui z hz (PSpace.relRatio (Sp k) ix j.1)) -
          (show (PN k N).Os z from (πPN k N).spStalk z (ev_y (MvPolynomial.X j)))) *
          (show (PN k N).Os z from PSpace.relX (Sp k) ix z) := fun z hz => by
    change powModVal k ((1 : ℕ) : ℤ) ((PSpace.relO1 (Sp k) (Fin (N + 1)) ^ (1 : ℕ)).sectionOfReg (PSpace.poly L) (PSpace.reg_poly hL_hom)) z = _
    rw [powModVal_sectionOfReg_poly k L hL_hom z]
    dsimp only [L]
    rw [map_sub, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      ← PSpace.relX_mul_relRatio (Sp k) ix j.1 z hz]
    ring
  refine ⟨L, hL_hom, ?_, ?_⟩
  · rw [heval_L y hy_ix]
    refine Ideal.mul_mem_right _ _ ?_
    have h1 := hry ((PN k N).germOs Ui y hy_ix (PSpace.relRatio (Sp k) ix j.1))
    have h2 : ry ((PN k N).germOs Ui y hy_ix (PSpace.relRatio (Sp k) ix j.1)) = ev_y (MvPolynomial.X j) := by
      dsimp only [ev_y, e]
      rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        PSpace.relChartSpecEquiv_X]
    rwa [h2] at h1
  · rw [heval_L x hix]
    refine IsUnit.mul ?_ hix_u
    by_contra hnu
    let rx_j : (PN k N).Os x := (PN k N).germOs Ui x hix (PSpace.relRatio (Sp k) ix j.1)
    have hmem : rx_j - spx (ev_y (MvPolynomial.X j)) ∈ IsLocalRing.maximalIdeal ((PN k N).Os x) :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hrx_kills : ∀ r ∈ IsLocalRing.maximalIdeal ((PN k N).Os x), rx r = 0 := by
      intro r hr
      by_contra hne
      have hsp_mem : spx (rx r) ∈ IsLocalRing.maximalIdeal ((PN k N).Os x) := by
        have h1 := Ideal.sub_mem _ hr (hrx r)
        simpa using h1
      have hcu : IsUnit (spx (rx r)) := (isUnit_iff_ne_zero.mpr hne).map spx
      exact (IsLocalRing.mem_maximalIdeal _).mp hsp_mem hcu
    have hrx_sp : ∀ c : k, rx (spx c) = c := by
      intro c
      by_contra hne
      have hcu : IsUnit (c - rx (spx c)) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))
      have hcu_os : IsUnit (spx (c - rx (spx c))) := hcu.map spx
      have h1 : spx (c - rx (spx c)) ∈ IsLocalRing.maximalIdeal ((PN k N).Os x) := by
        rw [map_sub]
        exact hrx (spx c)
      exact (IsLocalRing.mem_maximalIdeal _).mp h1 hcu_os
    have hevx : rx rx_j = ev_x (MvPolynomial.X j) := by
      simp only [rx_j, ev_x, e, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [PSpace.relChartSpecEquiv_X]
    have h0 : rx (rx_j - spx (ev_y (MvPolynomial.X j))) = 0 := hrx_kills _ hmem
    rw [map_sub, hevx, hrx_sp, sub_eq_zero] at h0
    exact hj h0

private lemma mem_maximal_germ_of_mem_primeIdeal {N : ℕ} {x : PN k N}
    {Ui : (PN k N).Opens} (hUi : IsAffineOpen Ui) (hxUi : x ∈ Ui)
    {f : Γ(PN k N, Ui)}
    (hf : f ∈ (hUi.primeIdealOf ⟨x, hxUi⟩).asIdeal) :
    (PN k N).germOs Ui x hxUi f ∈ IsLocalRing.maximalIdeal ((PN k N).Os x) := by
  let Px : Ideal Γ(PN k N, Ui) := (hUi.primeIdealOf ⟨x, hxUi⟩).asIdeal
  let _ : Algebra Γ(PN k N, Ui) ((PN k N).Os x) := ((PN k N).germOs Ui x hxUi).toAlgebra
  have : IsLocalization Px.primeCompl ((PN k N).Os x) := hUi.isLocalization_stalk ⟨x, hxUi⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu0
  have hne_top : Ideal.map (algebraMap Γ(PN k N, Ui) ((PN k N).Os x)) Px ≠ ⊤ := by
    intro htop
    have h1' : (1 : (PN k N).Os x) ∈ Ideal.map (algebraMap Γ(PN k N, Ui) ((PN k N).Os x)) Px :=
      htop ▸ Submodule.mem_top
    have hclear : ∀ w ∈ Ideal.map (algebraMap Γ(PN k N, Ui) ((PN k N).Os x)) Px,
        ∃ s ∈ Px.primeCompl, ∃ a ∈ Px,
          w * algebraMap Γ(PN k N, Ui) ((PN k N).Os x) s =
            algebraMap Γ(PN k N, Ui) ((PN k N).Os x) a := fun w hw => by
      refine Submodule.span_induction (p := fun w _ =>
          ∃ s ∈ Px.primeCompl, ∃ a ∈ Px,
            w * algebraMap Γ(PN k N, Ui) ((PN k N).Os x) s =
              algebraMap Γ(PN k N, Ui) ((PN k N).Os x) a) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨1, Px.primeCompl.one_mem, a, ha, by rw [map_one, mul_one]⟩
      · exact ⟨1, Px.primeCompl.one_mem, 0, Px.zero_mem, by rw [zero_mul, map_zero]⟩
      · rintro w₁ w₂ _ _ ⟨s₁, hs₁, a₁, ha₁, eq₁⟩ ⟨s₂, hs₂, a₂, ha₂, eq₂⟩
        refine ⟨s₁ * s₂, Px.primeCompl.mul_mem hs₁ hs₂, a₁ * s₂ + a₂ * s₁,
          Px.add_mem (Ideal.mul_mem_right _ Px ha₁) (Ideal.mul_mem_right _ Px ha₂), ?_⟩
        calc (w₁ + w₂) * algebraMap Γ(PN k N, Ui) ((PN k N).Os x) (s₁ * s₂)
            = (w₁ * algebraMap Γ(PN k N, Ui) ((PN k N).Os x) s₁) *
                algebraMap Γ(PN k N, Ui) ((PN k N).Os x) s₂ +
              (w₂ * algebraMap Γ(PN k N, Ui) ((PN k N).Os x) s₂) *
                algebraMap Γ(PN k N, Ui) ((PN k N).Os x) s₁ := by rw [map_mul]; ring
          _ = algebraMap Γ(PN k N, Ui) ((PN k N).Os x) (a₁ * s₂ + a₂ * s₁) := by
                rw [eq₁, eq₂, map_add, map_mul, map_mul]
      · rintro c w _ ⟨s, hs, a, ha, eqw⟩
        obtain ⟨⟨b0, sc⟩, hbc⟩ := IsLocalization.surj Px.primeCompl c
        refine ⟨s * sc.1, Px.primeCompl.mul_mem hs sc.2, b0 * a, Ideal.mul_mem_left _ b0 ha, ?_⟩
        calc (c • w) * algebraMap Γ(PN k N, Ui) ((PN k N).Os x) (s * sc.1)
            = (c * algebraMap Γ(PN k N, Ui) ((PN k N).Os x) sc.1) *
                (w * algebraMap Γ(PN k N, Ui) ((PN k N).Os x) s) := by rw [smul_eq_mul, map_mul]; ring
          _ = algebraMap Γ(PN k N, Ui) ((PN k N).Os x) (b0 * a) := by rw [hbc, eqw, map_mul]
    obtain ⟨s, hs, a, ha, heq⟩ := hclear 1 h1'
    rw [one_mul] at heq
    obtain ⟨t0, ht0⟩ := (IsLocalization.eq_iff_exists Px.primeCompl (S := (PN k N).Os x)).mp heq
    have hts : t0.1 * s ∈ Px := by
      have : t0.1 * s = t0.1 * a := by simpa [mul_one] using ht0
      rw [this]; exact Ideal.mul_mem_left _ t0.1 ha
    rcases (hUi.primeIdealOf ⟨x, hxUi⟩).isPrime.mem_or_mem hts with htP | hsP
    · exact (t0.2 htP).elim
    · exact hs hsP
  exact hne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf) hu0)

set_option maxHeartbeats 400000 in
/-- **Uniform effective jet surjectivity on any monogenic 0-dimensional subscheme of `ℙ^N_k`**:
for any `Q.FP` supported on a finite set `pts` of closed points with `finrank k (S (πPN k N) Q) ≤ m + 1`
such that each stalk `Q x` is generated by a single element over `(PN k N).Os x`, there exists a single
global section `σ : Q.Sections` such that `evalQSec k Q m σ` is surjective! -/
theorem H0_zero_dim_subscheme_surj_monogenic [IsAlgClosed k] {N : ℕ}
    {Q : ModSh.{0, 0, 0} (PN k N).𝒪} (hQ : Q.FP)
    (pts : Finset (PN k N)) (hSclosed : ∀ y ∈ pts, IsClosed ({y} : Set (PN k N)))
    (hsupp : ∀ x ∉ pts, Subsingleton (Q x))
    (hmono : ∀ x ∈ pts, ∃ v : Q x, Submodule.span ((PN k N).Os x) {v} = ⊤)
    (m : ℕ) (hm : Module.finrank k (S (πPN k N) Q) ≤ m + 1) :
    ∃ σ : Q.Sections, Function.Surjective (evalQSec k Q m σ) := by
  classical
  let pts' : Finset (PN k N) := pts.filter (fun x => Nontrivial (Q x))
  have hpts'_sub : pts' ⊆ pts := Finset.filter_subset _ pts
  have hSclosed' : ∀ y ∈ pts', IsClosed ({y} : Set (PN k N)) := fun y hy => hSclosed y (hpts'_sub hy)
  have hsupp' : ∀ x ∉ pts', Subsingleton (Q x) := fun x hx => by
    by_cases hxpts : x ∈ pts
    · exact not_nontrivial_iff_subsingleton.mp fun h => hx (Finset.mem_filter.mpr ⟨hxpts, h⟩)
    · exact hsupp x hxpts
  have hnt' : ∀ x ∈ pts', Nontrivial (Q x) := fun x hx => (Finset.mem_filter.mp hx).2
  have hex_v0 : ∀ x : pts', ∃ v : Q x.1, Submodule.span ((PN k N).Os x.1) {v} = ⊤ :=
    fun x => hmono x.1 (hpts'_sub x.2)
  choose v0 hv0_gen using hex_v0
  have hex_e : ∀ x : pts', ∃ e : ℕ, 1 ≤ e ∧ e ≤ Module.finrank k (Q x.1) ∧
      ∀ r ∈ IsLocalRing.maximalIdeal ((PN k N).Os x.1) ^ e, ∀ v : Q x.1, r • v = 0 := fun x =>
    (exists_max_pow_kill_of_fp k hQ pts hSclosed hsupp x.1 (hpts'_sub x.2) (hnt' x.1 x.2)).2
  choose e he_pos he_le he_kill using hex_e
  have hsum_e : ∑ x : pts', e x ≤ m + 1 := by
    calc ∑ x : pts', e x
        ≤ ∑ x : pts', Module.finrank k (Q x.1) := Finset.sum_le_sum fun x _ => he_le x
      _ = ∑ x ∈ pts', Module.finrank k (Q x) := Finset.sum_coe_sort pts' (fun x => Module.finrank k (Q x))
      _ ≤ ∑ x ∈ pts, Module.finrank k (Q x) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ pts)
      _ = Module.finrank k (S (πPN k N) Q) :=
          (finrank_sections_eq_sum_finrank k hQ pts hSclosed hsupp).symm
      _ ≤ m + 1 := hm
  have hex_ix : ∀ x : pts', ∃ i : Fin (N + 1), x.1 ∈ PSpace.relChart (Sp k) i := fun x =>
    PSpace.exists_mem_relChart (Sp k) x.1
  choose ix hxUi using hex_ix
  have hrel_u : ∀ x : pts', IsUnit (PSpace.relX (Sp k) (ix x) x.1) := fun x =>
    (PSpace.isUnit_relX (Sp k) (ix x) x.1).mpr (hxUi x)
  have hex_gden : ∀ x : pts', ∃ g : Γ(PN k N, PSpace.relChart (Sp k) (ix x)),
      g ∈ ((PSpace.isAffineOpen_relChart (Sp k) (ix x)).primeIdealOf ⟨x.1, hxUi x⟩).asIdeal.primeCompl := by
    intro x
    let Ui_x : (PN k N).Opens := PSpace.relChart (Sp k) (ix x)
    have hUi_x : IsAffineOpen Ui_x := PSpace.isAffineOpen_relChart (Sp k) (ix x)
    let _ : Algebra Γ(PN k N, Ui_x) ((PN k N).Os x.1) :=
      ((PN k N).germOs Ui_x x.1 (hxUi x)).toAlgebra
    have : IsLocalization (hUi_x.primeIdealOf ⟨x.1, hxUi x⟩).asIdeal.primeCompl ((PN k N).Os x.1) :=
      hUi_x.isLocalization_stalk ⟨x.1, hxUi x⟩
    obtain ⟨⟨_, ⟨g, hg⟩⟩, _⟩ := IsLocalization.surj (hUi_x.primeIdealOf ⟨x.1, hxUi x⟩).asIdeal.primeCompl (1 : (PN k N).Os x.1)
    exact ⟨g, hg⟩
  choose g_den hg_den using hex_gden
  have hg_den_u : ∀ x : pts', IsUnit ((PN k N).germOs (PSpace.relChart (Sp k) (ix x)) x.1 (hxUi x) (g_den x)) := fun x => by
    let _ : Algebra Γ(PN k N, PSpace.relChart (Sp k) (ix x)) ((PN k N).Os x.1) :=
      ((PN k N).germOs (PSpace.relChart (Sp k) (ix x)) x.1 (hxUi x)).toAlgebra
    have : IsLocalization ((PSpace.isAffineOpen_relChart (Sp k) (ix x)).primeIdealOf ⟨x.1, hxUi x⟩).asIdeal.primeCompl
        ((PN k N).Os x.1) :=
      (PSpace.isAffineOpen_relChart (Sp k) (ix x)).isLocalization_stalk ⟨x.1, hxUi x⟩
    exact IsLocalization.map_units
      (M := ((PSpace.isAffineOpen_relChart (Sp k) (ix x)).primeIdealOf ⟨x.1, hxUi x⟩).asIdeal.primeCompl)
      (S := (PN k N).Os x.1) ⟨g_den x, hg_den x⟩
  obtain ⟨σ, hσ⟩ := glue_stalks_of_fp k pts' hSclosed' hsupp' v0
  refine ⟨σ, fun t => ?_⟩
  have hex_ax : ∀ x : pts', ∃ a : (PN k N).Os x.1, a • σ.app x.1 () = t.app x.1 () := by
    intro x
    have hmem : t.app x.1 () ∈ Submodule.span ((PN k N).Os x.1) {σ.app x.1 ()} := by
      rw [hσ x, hv0_gen x]; trivial
    rw [Submodule.mem_span_singleton] at hmem
    exact ⟨hmem.choose, hmem.choose_spec⟩
  choose a_st ha_st using hex_ax
  have hex_ux : ∀ x : pts', ∃ u : ((O1N k N).powMod (m : ℤ)).Sections,
      powModVal k (m : ℤ) u x.1 • σ.app x.1 () = t.app x.1 () ∧
      ∀ y : pts', y ≠ x → powModVal k (m : ℤ) u y.1 ∈ IsLocalRing.maximalIdeal ((PN k N).Os y.1) ^ (e y) := by
    intro x
    have hex_L : ∀ y : { y : pts' // y ≠ x }, ∃ (L : MvPolynomial (Fin (N + 1)) k) (hL : L.IsHomogeneous 1),
        powModVal k 1 ((O1N k N ^ (1 : ℤ)).sectionOfReg (PSpace.poly L) (PSpace.reg_poly hL)) y.1.1 ∈
          IsLocalRing.maximalIdeal ((PN k N).Os y.1.1) ∧
        IsUnit (powModVal k 1 ((O1N k N ^ (1 : ℤ)).sectionOfReg (PSpace.poly L) (PSpace.reg_poly hL)) x.1) := fun y =>
      exists_hom_linear_sep k (hSclosed' x.1 x.2) (hSclosed' y.1.1 y.1.2) (fun h => y.2 (Subtype.ext h.symm))
    choose L hL_hom hL_y0 hL_xu using hex_L
    let degF : ℕ := ∑ y ∈ Finset.univ.erase x, e y
    let L_ext : pts' → MvPolynomial (Fin (N + 1)) k := fun y =>
      if h : y = x then 1 else L ⟨y, h⟩
    let F_x : MvPolynomial (Fin (N + 1)) k := ∏ y ∈ Finset.univ.erase x, (L_ext y) ^ (e y)
    have hF_hom : F_x.IsHomogeneous degF := by
      refine MvPolynomial.IsHomogeneous.prod (Finset.univ.erase x) (fun y => (L_ext y) ^ (e y)) e fun y hy => ?_
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      dsimp only [L_ext]
      rw [dite_eq_right (fun h => hyx h)]
      simpa [one_mul] using (hL_hom ⟨y, hyx⟩).pow (e y)
    let L_pad : MvPolynomial (Fin (N + 1)) k := MvPolynomial.X (ix x)
    have hLpad_hom : L_pad.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X k (ix x)
    let d : ℕ := e x - 1
    have hdeg_le : degF + d ≤ m := by
      have h1 : e x + degF = ∑ y : pts', e y := Finset.add_sum_erase Finset.univ e (Finset.mem_univ x)
      have h2 : 1 ≤ e x := he_pos x
      omega
    let Ui : (PN k N).Opens := PSpace.relChart (Sp k) (ix x)
    have hUi : IsAffineOpen Ui := PSpace.isAffineOpen_relChart (Sp k) (ix x)
    let eUi : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k ≃+* Γ(PN k N, Ui) :=
      PSpace.relChartSpecEquiv (CommRingCat.of k) (ix x)
    let Px : Ideal Γ(PN k N, Ui) := (hUi.primeIdealOf ⟨x.1, hxUi x⟩).asIdeal
    let _ : Algebra Γ(PN k N, Ui) ((PN k N).Os x.1) := ((PN k N).germOs Ui x.1 (hxUi x)).toAlgebra
    have : IsLocalization Px.primeCompl ((PN k N).Os x.1) := hUi.isLocalization_stalk ⟨x.1, hxUi x⟩
    have hPx_max : Px.IsMaximal := by
      have hP_prime := (hUi.primeIdealOf ⟨x.1, hxUi x⟩).isPrime
      refine Ideal.isMaximal_iff.mpr
        ⟨fun h1 => hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), fun M g hPM hgP hgM => ?_⟩
      by_contra h1
      obtain ⟨N_id, hN_max, hM_le_N⟩ := Ideal.exists_le_maximal M (fun htop => h1 (htop ▸ Submodule.mem_top))
      have hspec : (⟨Px, hP_prime⟩ : Spec Γ(PN k N, Ui)) ⤳ ⟨N_id, hN_max.isPrime⟩ :=
        (PrimeSpectrum.le_iff_specializes _ _).mp (hPM.trans hM_le_N)
      have hspec_x : x.1 ⤳ hUi.fromSpec ⟨N_id, hN_max.isPrime⟩ := by
        have h' := hspec.map hUi.fromSpec.continuous
        rwa [hUi.fromSpec_primeIdealOf ⟨x.1, hxUi x⟩] at h'
      have hx_eq := Set.mem_singleton_iff.mp ((hSclosed' x.1 x.2).closure_eq ▸ specializes_iff_mem_closure.mp hspec_x)
      have hPeq : Px = N_id := congrArg PrimeSpectrum.asIdeal
        (hUi.fromSpec.injective ((hUi.fromSpec_primeIdealOf ⟨x.1, hxUi x⟩).trans hx_eq.symm))
      exact hgP (by rw [hPeq]; exact hM_le_N hgM)
    obtain ⟨ax, hax⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k (I := Px.comap eUi.toRingHom)
      (Ideal.comap_isMaximal_of_surjective eUi.toRingHom eUi.surjective)
    let dehom : MvPolynomial (Fin (N + 1)) k →+* MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k :=
      (MvPolynomial.aeval (fun i : Fin (N + 1) =>
        if h : i = ix x then (1 : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k)
        else MvPolynomial.X ⟨i, h⟩)).toRingHom
    let invPoly : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k := dehom F_x
    let ratioAt : { l : Fin (N + 1) // l ≠ ix x } → (PN k N).Os x.1 := fun j =>
      (PN k N).germOs Ui x.1 (hxUi x) (PSpace.relRatio (Sp k) (ix x) j.1)
    let relXOs : Fin (N + 1) → (PN k N).Os x.1 := fun i => PSpace.relX (Sp k) i x.1
    have hsp_eq_germ : ∀ c0 : k,
        ((πPN k N).spStalk x.1 c0 : (PN k N).Os x.1) =
          (PN k N).germOs Ui x.1 (hxUi x) (eUi (MvPolynomial.C c0)) := fun c0 => by
      dsimp only [eUi]
      rw [PSpace.relChartSpecEquiv_C]
      change (πPN k N).spStalk x.1 c0 =
        (PN k N).germOs Ui x.1 (hxUi x)
          ((πPN k N).appLE ⊤ Ui le_top ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c0))
      have h2 : (PN k N).germOs ((πPN k N) ⁻¹ᵁ ⊤) x.1 trivial
          ((πPN k N).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c0)) =
          (πPN k N).spStalk x.1 c0 :=
        (spStalk_eq_germ_top k x.1 c0).symm
      rw [← h2]
      exact ((PN k N).germOs_res (homOfLE (le_top : Ui ≤ (πPN k N) ⁻¹ᵁ ⊤)) x.1 (hxUi x) _).symm
    have heval_ratio : ∀ (p : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k),
        ((PN k N).germOs Ui x.1 (hxUi x) (eUi p) : (PN k N).Os x.1) =
          MvPolynomial.eval₂Hom ((πPN k N).spStalk x.1) ratioAt p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.eval₂Hom_C]
        exact (hsp_eq_germ c).symm
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X p₁ j ih =>
        simp only [map_mul, MvPolynomial.eval₂Hom_X', ih]
        congr 1
        dsimp only [eUi, ratioAt]
        rw [PSpace.relChartSpecEquiv_X]
    have heval_hom_dehom : ∀ {d0 : ℕ} (p : MvPolynomial (Fin (N + 1)) k),
        p.IsHomogeneous d0 →
        MvPolynomial.eval₂Hom ((πPN k N).spStalk x.1) (fun i => PSpace.relX (Sp k) i x.1) p =
          (relXOs (ix x)) ^ d0 * (PN k N).germOs Ui x.1 (hxUi x) (eUi (dehom p)) := by
      intro d0 p hp
      conv_lhs => rw [p.as_sum, map_sum]
      conv_rhs => rw [p.as_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hdeg : m.sum (fun _ c => c) = d0 := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hm)
      have hmon : (MvPolynomial.monomial m (MvPolynomial.coeff m p) : MvPolynomial (Fin (N + 1)) k) =
          MvPolynomial.C (MvPolynomial.coeff m p) * ∏ i : Fin (N + 1), (MvPolynomial.X i) ^ (m i) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have hdehom_mon : dehom (MvPolynomial.monomial m (MvPolynomial.coeff m p)) =
          MvPolynomial.C (MvPolynomial.coeff m p) *
            ∏ j : { l : Fin (N + 1) // l ≠ ix x }, (MvPolynomial.X j) ^ (m j.1) := by
        rw [hmon, map_mul, map_prod]
        congr 1
        · simp [dehom]
        · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (ix x))]
          have hix1 : dehom ((MvPolynomial.X (ix x) : MvPolynomial (Fin (N + 1)) k) ^ m (ix x)) = 1 := by
            rw [map_pow]; simp [dehom]
          rw [hix1, one_mul]
          refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩, Subtype.ext rfl⟩) (fun i hi => ?_)
          have hne : i ≠ ix x := (Finset.mem_erase.mp hi).1
          simp [dehom, hne]
      rw [hdehom_mon, hmon, map_mul, map_prod]
      simp only [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', map_pow]
      have hsplit : (∏ i : Fin (N + 1), relXOs i ^ m i) =
          relXOs (ix x) ^ m (ix x) * ∏ j : { l : Fin (N + 1) // l ≠ ix x }, relXOs j.1 ^ m j.1 := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i => relXOs i ^ m i) (Finset.mem_univ (ix x))]
        congr 1
        exact Finset.prod_subtype (Finset.univ.erase (ix x)) (p := fun i : Fin (N + 1) => i ≠ ix x)
          (fun i => by simp) (fun i => relXOs i ^ m i)
      have hprod_ratio : (∏ j : { l : Fin (N + 1) // l ≠ ix x }, relXOs j.1 ^ m j.1) =
          (relXOs (ix x)) ^ (∑ j : { l : Fin (N + 1) // l ≠ ix x }, m j.1) *
            ∏ j : { l : Fin (N + 1) // l ≠ ix x }, ratioAt j ^ m j.1 := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hrj : relXOs j.1 = ratioAt j * relXOs (ix x) :=
          (PSpace.relX_mul_relRatio (Sp k) (ix x) j.1 x.1 (hxUi x)).symm.trans (mul_comm _ _)
        rw [hrj, mul_pow]
        ring
      have hsum_deg : m (ix x) + ∑ j : { l : Fin (N + 1) // l ≠ ix x }, m j.1 = d0 := by
        have hsum0 : m.sum (fun _ c => c) = ∑ i : Fin (N + 1), m i :=
          Finsupp.sum_fintype m (fun _ c => c) (fun _ => rfl)
        rw [← Finset.add_sum_erase Finset.univ m (Finset.mem_univ (ix x))] at hsum0
        have hsub : (∑ i ∈ Finset.univ.erase (ix x), m i) =
            ∑ j : { l : Fin (N + 1) // l ≠ ix x }, m j.1 :=
          Finset.sum_subtype (Finset.univ.erase (ix x)) (p := fun i : Fin (N + 1) => i ≠ ix x)
            (fun i => by simp) (fun i => m i)
        rw [hsub] at hsum0
        exact hsum0.symm.trans hdeg
      rw [hsplit, hprod_ratio]
      have hpow : relXOs (ix x) ^ m (ix x) *
          ((relXOs (ix x)) ^ (∑ j : { l : Fin (N + 1) // l ≠ ix x }, m j.1) *
            ∏ j : { l : Fin (N + 1) // l ≠ ix x }, ratioAt j ^ m j.1) =
          (relXOs (ix x)) ^ d0 * ∏ j : { l : Fin (N + 1) // l ≠ ix x }, ratioAt j ^ m j.1 := by
        rw [← mul_assoc, ← pow_add, hsum_deg]
      rw [hpow]
      have heUi_prod : eUi (MvPolynomial.C (MvPolynomial.coeff m p) *
          ∏ j : { l : Fin (N + 1) // l ≠ ix x }, MvPolynomial.X j ^ m j.1) =
          eUi (MvPolynomial.C (MvPolynomial.coeff m p)) *
            ∏ j : { l : Fin (N + 1) // l ≠ ix x }, (eUi (MvPolynomial.X j)) ^ m j.1 := by
        rw [map_mul, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun j _ => map_pow eUi _ _
      have hX_germ : ∀ j : { l : Fin (N + 1) // l ≠ ix x },
          ((PN k N).germOs Ui x.1 (hxUi x) (eUi (MvPolynomial.X j))) = ratioAt j := fun j => by
        rw [heval_ratio, MvPolynomial.eval₂Hom_X']
      rw [heUi_prod, map_mul, map_prod]
      simp only [map_pow]
      rw [heval_ratio, MvPolynomial.eval₂Hom_C]
      have hprod_eq : (∏ j : { l : Fin (N + 1) // l ≠ ix x },
          ((PN k N).germOs Ui x.1 (hxUi x) (eUi (MvPolynomial.X j))) ^ m j.1) =
          ∏ j : { l : Fin (N + 1) // l ≠ ix x }, ratioAt j ^ m j.1 :=
        Finset.prod_congr rfl fun j _ => by rw [hX_germ j]
      rw [hprod_eq]
      ring
    have hF_eq : MvPolynomial.eval₂Hom ((πPN k N).spStalk x.1) (fun i => PSpace.relX (Sp k) i x.1) F_x =
        (relXOs (ix x)) ^ degF * (PN k N).germOs Ui x.1 (hxUi x) (eUi invPoly) :=
      heval_hom_dehom F_x hF_hom
    let Y_loc : { l : Fin (N + 1) // l ≠ ix x } → MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k :=
      fun j => MvPolynomial.X j - MvPolynomial.C (ax j)
    let Z_hom : { l : Fin (N + 1) // l ≠ ix x } → MvPolynomial (Fin (N + 1)) k :=
      fun j => MvPolynomial.X j.1 - MvPolynomial.C (ax j) * MvPolynomial.X (ix x)
    have hZ_hom : ∀ j, (Z_hom j).IsHomogeneous 1 := fun j =>
      (MvPolynomial.isHomogeneous_X k j.1).sub
        (by simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (N + 1)) (ax j)).mul (hLpad_hom))
    have hZ_dehom : ∀ j, dehom (Z_hom j) = Y_loc j := fun j => by
      dsimp only [Z_hom, Y_loc]
      rw [map_sub, map_mul]
      simp only [dehom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      simp [j.2]
    have hZ_eval : ∀ j, MvPolynomial.eval₂Hom ((πPN k N).spStalk x.1) (fun i => PSpace.relX (Sp k) i x.1) (Z_hom j) =
        relXOs (ix x) * (PN k N).germOs Ui x.1 (hxUi x) (eUi (Y_loc j)) := by
      intro j
      rw [← hZ_dehom j]
      have h1 := heval_hom_dehom (Z_hom j) (hZ_hom j)
      rw [pow_one] at h1
      exact h1
    let Ia : Ideal (MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k) :=
      Ideal.span (Set.range Y_loc)
    have hIa_eq_Px : Ia = Px.comap eUi.toRingHom := by
      have h1 : Ia = MvPolynomial.vanishingIdeal k {ax} := by
        apply le_antisymm
        · rw [Ideal.span_le]
          rintro _ ⟨j, rfl⟩
          dsimp only [Y_loc]
          rw [SetLike.mem_coe, MvPolynomial.mem_vanishingIdeal_singleton_iff]
          simp
        · intro p hp
          rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hp
          have hsub : ∀ q : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k,
              q - MvPolynomial.C (MvPolynomial.aeval ax q) ∈ Ia := fun q => by
            induction q using MvPolynomial.induction_on with
            | C c => simp
            | add p₁ p₂ ih₁ ih₂ =>
              rw [map_add, map_add]
              have : p₁ + p₂ - (MvPolynomial.C (MvPolynomial.aeval ax p₁) + MvPolynomial.C (MvPolynomial.aeval ax p₂)) =
                  (p₁ - MvPolynomial.C (MvPolynomial.aeval ax p₁)) + (p₂ - MvPolynomial.C (MvPolynomial.aeval ax p₂)) := by
                ring
              rw [this]; exact Ia.add_mem ih₁ ih₂
            | mul_X p₁ j ih₁ =>
              rw [map_mul, map_mul, MvPolynomial.aeval_X]
              have : p₁ * MvPolynomial.X j - MvPolynomial.C (MvPolynomial.aeval ax p₁) * MvPolynomial.C (ax j) =
                  (p₁ - MvPolynomial.C (MvPolynomial.aeval ax p₁)) * MvPolynomial.X j +
                    MvPolynomial.C (MvPolynomial.aeval ax p₁) * Y_loc j := by
                dsimp only [Y_loc]; ring
              rw [this]
              exact Ia.add_mem (Ia.mul_mem_right _ ih₁) (Ia.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self j)))
          have hp' := hsub p
          rwa [hp, map_zero, sub_zero] at hp'
      exact h1.trans hax.symm
    have hIa_eq_van : Ia = MvPolynomial.vanishingIdeal k {ax} := hIa_eq_Px.trans hax
    have hinv_ne : MvPolynomial.aeval ax invPoly ≠ 0 := by
      have hinv_unit : IsUnit (MvPolynomial.aeval ax invPoly) := by
        dsimp only [invPoly, F_x]
        have hprod_u : ∀ (T : Finset pts') (hTx : x ∉ T),
            IsUnit (MvPolynomial.aeval ax (dehom (∏ y ∈ T, (L_ext y) ^ (e y)))) := fun T hTx => by
          induction T using Finset.induction with
          | empty => simp
          | @insert y T' hy ih =>
            rw [Finset.prod_insert hy, map_mul, map_mul]
            refine IsUnit.mul ?_ (ih fun h => hTx (Finset.mem_insert_of_mem h))
            have hyx : y ≠ x := fun h => hTx (h ▸ Finset.mem_insert_self y T')
            dsimp only [L_ext]
            rw [dite_eq_right (fun h => hyx h), map_pow, map_pow]
            refine IsUnit.pow (e y) ?_
            rw [isUnit_iff_ne_zero]
            intro h0
            have hLy_eq : (PN k N).germOs Ui x.1 (hxUi x) (eUi (dehom (L ⟨y, hyx⟩))) * relXOs (ix x) =
                powModVal k 1 ((O1N k N ^ (1 : ℤ)).sectionOfReg (PSpace.poly (L ⟨y, hyx⟩)) (PSpace.reg_poly (hL_hom ⟨y, hyx⟩))) x.1 := by
              change (PN k N).germOs Ui x.1 (hxUi x) (eUi (dehom (L ⟨y, hyx⟩))) * relXOs (ix x) =
                powModVal k ((1 : ℕ) : ℤ) ((PSpace.relO1 (Sp k) (Fin (N + 1)) ^ (1 : ℕ)).sectionOfReg (PSpace.poly (L ⟨y, hyx⟩)) (PSpace.reg_poly (hL_hom ⟨y, hyx⟩))) x.1
              rw [powModVal_sectionOfReg_poly k (L ⟨y, hyx⟩) (hL_hom ⟨y, hyx⟩) x.1]
              have h1 := heval_hom_dehom (L ⟨y, hyx⟩) (hL_hom ⟨y, hyx⟩)
              rw [pow_one] at h1
              rw [h1, mul_comm]
            have hy_u : IsUnit ((PN k N).germOs Ui x.1 (hxUi x) (eUi (dehom (L ⟨y, hyx⟩)))) := by
              have hprod_u0 : IsUnit ((PN k N).germOs Ui x.1 (hxUi x) (eUi (dehom (L ⟨y, hyx⟩))) * relXOs (ix x)) := by
                rw [hLy_eq]; exact hL_xu ⟨y, hyx⟩
              exact isUnit_of_mul_isUnit_left hprod_u0
            have hy_Px : eUi (dehom (L ⟨y, hyx⟩)) ∈ Px := by
              have hmem_comap : dehom (L ⟨y, hyx⟩) ∈ Px.comap eUi.toRingHom := by
                rw [← hIa_eq_Px, hIa_eq_van, MvPolynomial.mem_vanishingIdeal_singleton_iff]
                exact h0
              exact Ideal.mem_comap.mp hmem_comap
            exact (IsLocalRing.mem_maximalIdeal _).mp
              (mem_maximal_germ_of_mem_primeIdeal k hUi (hxUi x) hy_Px) hy_u
        exact hprod_u (Finset.univ.erase x) (Finset.notMem_erase x Finset.univ)
      exact hinv_unit.ne_zero
    have hinv_germ_u : IsUnit ((PN k N).germOs Ui x.1 (hxUi x) (eUi invPoly)) := by
      have hsub : eUi (invPoly - MvPolynomial.C (MvPolynomial.aeval ax invPoly)) ∈ Px := by
        have hm : invPoly - MvPolynomial.C (MvPolynomial.aeval ax invPoly) ∈ Px.comap eUi.toRingHom := by
          rw [← hIa_eq_Px, hIa_eq_van, MvPolynomial.mem_vanishingIdeal_singleton_iff]
          simp
        exact Ideal.mem_comap.mp hm
      have hsub_max := mem_maximal_germ_of_mem_primeIdeal k hUi (hxUi x) hsub
      have hcu : IsUnit ((PN k N).germOs Ui x.1 (hxUi x) (eUi (MvPolynomial.C (MvPolynomial.aeval ax invPoly)))) := by
        have heq := hsp_eq_germ (MvPolynomial.aeval ax invPoly)
        rw [← heq]
        exact (isUnit_iff_ne_zero.mpr hinv_ne).map ((πPN k N).spStalk x.1)
      let u1 : ((PN k N).Os x.1)ˣ := hcu.unit
      let m1 : (PN k N).Os x.1 :=
        -(u1⁻¹.val * (PN k N).germOs Ui x.1 (hxUi x) (eUi (invPoly - MvPolynomial.C (MvPolynomial.aeval ax invPoly))))
      have hm1 : m1 ∈ IsLocalRing.maximalIdeal ((PN k N).Os x.1) :=
        (IsLocalRing.maximalIdeal ((PN k N).Os x.1)).neg_mem (Ideal.mul_mem_left _ _ hsub_max)
      have h1_add : IsUnit (1 - m1) := by
        by_contra hnu
        have h1m : 1 - m1 ∈ IsLocalRing.maximalIdeal ((PN k N).Os x.1) := (IsLocalRing.mem_maximalIdeal _).mpr hnu
        have htop : (1 : (PN k N).Os x.1) ∈ IsLocalRing.maximalIdeal ((PN k N).Os x.1) := by
          have := Ideal.add_mem _ hm1 h1m
          rwa [add_sub_cancel] at this
        exact (IsLocalRing.maximalIdeal.isMaximal ((PN k N).Os x.1)).ne_top (Ideal.eq_top_of_isUnit_mem _ htop isUnit_one)
      have h1u : (PN k N).germOs Ui x.1 (hxUi x) (eUi invPoly) = u1.val * (1 - m1) := by
        have hsub_g : (PN k N).germOs Ui x.1 (hxUi x) (eUi (invPoly - MvPolynomial.C (MvPolynomial.aeval ax invPoly))) =
            (PN k N).germOs Ui x.1 (hxUi x) (eUi invPoly) - u1.val := by
          rw [map_sub, map_sub, hcu.unit_spec]
        dsimp only [m1]
        rw [hsub_g, sub_neg_eq_add, mul_add, mul_one, ← mul_assoc u1.val u1⁻¹.val, Units.mul_inv, one_mul]
        ring
      rw [h1u]
      exact hcu.mul h1_add
    have hmap_px : ∀ f ∈ Px, (PN k N).germOs Ui x.1 (hxUi x) f ∈ IsLocalRing.maximalIdeal ((PN k N).Os x.1) :=
      fun _ hf => mem_maximal_germ_of_mem_primeIdeal k hUi (hxUi x) hf
    have hmap0 : Ideal.map ((PN k N).germOs Ui x.1 (hxUi x)) Px ≤
        IsLocalRing.maximalIdeal ((PN k N).Os x.1) := by
      rw [Ideal.map_le_iff_le_comap]
      intro a0 ha0
      exact hmap_px a0 ha0
    have hmap_pow : ∀ n : ℕ, Ideal.map ((PN k N).germOs Ui x.1 (hxUi x)) (Px ^ n) ≤
        IsLocalRing.maximalIdeal ((PN k N).Os x.1) ^ n := fun n => by
      induction n with
      | zero => intro w hw; rw [pow_zero, Ideal.one_eq_top] at hw ⊢; trivial
      | succ n ih =>
        rw [pow_succ, pow_succ, Ideal.map_mul]
        exact Ideal.mul_mono ih hmap0
    let u_inv_unit : ((PN k N).Os x.1)ˣ := ((hrel_u x).unit ^ m) * hinv_germ_u.unit
    let W_x : (PN k N).Os x.1 := u_inv_unit⁻¹.val * a_st x
    obtain ⟨⟨g_num_t, ⟨g_den_t, hg_den_t⟩⟩, hg_at⟩ := IsLocalization.surj Px.primeCompl W_x
    have hg_dent_u : IsUnit ((PN k N).germOs Ui x.1 (hxUi x) g_den_t) :=
      IsLocalization.map_units (M := Px.primeCompl) (S := (PN k N).Os x.1) ⟨g_den_t, hg_den_t⟩
    have hg_at' : (PN k N).germOs Ui x.1 (hxUi x) g_den_t * W_x =
        (PN k N).germOs Ui x.1 (hxUi x) g_num_t := by
      rw [mul_comm]; exact hg_at
    let g_den_loc : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k := eUi.symm g_den_t
    let g_num_loc : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k := eUi.symm g_num_t
    have hg_den_nz : MvPolynomial.aeval ax g_den_loc ≠ 0 := by
      intro h0
      have hm : g_den_loc ∈ Px.comap eUi.toRingHom := by
        rw [← hIa_eq_Px, show Ia = MvPolynomial.vanishingIdeal k {ax} from hIa_eq_Px.trans hax,
          MvPolynomial.mem_vanishingIdeal_singleton_iff]
        exact h0
      exact hg_den_t (eUi.apply_symm_apply g_den_t ▸ Ideal.mem_comap.mp hm)
    -- Invert g_den_loc modulo Ia ^ (e x)
    let cDen : k := MvPolynomial.aeval ax g_den_loc
    let v_den : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k := MvPolynomial.C cDen⁻¹ * g_den_loc - 1
    have hv_den_mem : v_den ∈ Ia := by
      rw [show Ia = MvPolynomial.vanishingIdeal k {ax} from hIa_eq_Px.trans hax,
        MvPolynomial.mem_vanishingIdeal_singleton_iff]
      change MvPolynomial.aeval ax (MvPolynomial.C cDen⁻¹ * g_den_loc - 1) = 0
      rw [map_sub, map_mul, MvPolynomial.aeval_C, map_one,
        show algebraMap k k cDen⁻¹ = cDen⁻¹ from rfl, inv_mul_cancel₀ hg_den_nz, sub_self]
    let w_den : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k :=
      ∑ r ∈ Finset.range (e x), ((-1 : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k) ^ r) * v_den ^ r
    have hw_den_inv : g_den_loc * w_den - MvPolynomial.C cDen ∈ Ia ^ (e x) := by
      have h1v : 1 + v_den = MvPolynomial.C cDen⁻¹ * g_den_loc := by dsimp only [v_den]; ring
      have hgeom : (∑ r ∈ Finset.range (e x), ((-1 : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k) * v_den) ^ r) *
          (1 - (-1) * v_den) = 1 - ((-1) * v_den) ^ (e x) := by
        have hneg : (1 : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k) - (-1) * v_den =
            -((-1) * v_den - 1) := by ring
        rw [hneg]
        calc (∑ r ∈ Finset.range (e x), ((-1 : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k) * v_den) ^ r) *
              -((-1) * v_den - 1)
            = -(((-1) * v_den) ^ (e x) - 1) := by rw [mul_neg, ← geom_sum_mul]
          _ = 1 - ((-1) * v_den) ^ (e x) := by ring
      have hsum_eq : w_den = ∑ r ∈ Finset.range (e x), ((-1) * v_den) ^ r := by
        dsimp only [w_den]; refine Finset.sum_congr rfl fun r _ => (mul_pow _ _ _).symm
      rw [hsum_eq]
      have hmul_eq : 1 - (-1) * v_den = MvPolynomial.C cDen⁻¹ * g_den_loc := by rw [← h1v]; ring
      rw [hmul_eq] at hgeom
      have hgeom2 : g_den_loc * (∑ r ∈ Finset.range (e x), ((-1) * v_den) ^ r) - MvPolynomial.C cDen =
          -(MvPolynomial.C cDen * ((-1) * v_den) ^ (e x)) := by
        have hC : MvPolynomial.C cDen * (MvPolynomial.C cDen⁻¹ * g_den_loc) = g_den_loc := by
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg_den_nz, map_one, one_mul]
        have hmul : MvPolynomial.C cDen * ((∑ r ∈ Finset.range (e x), ((-1) * v_den) ^ r) *
            (MvPolynomial.C cDen⁻¹ * g_den_loc)) = g_den_loc * (∑ r ∈ Finset.range (e x), ((-1) * v_den) ^ r) := by
          calc MvPolynomial.C cDen * ((∑ r ∈ Finset.range (e x), ((-1) * v_den) ^ r) * (MvPolynomial.C cDen⁻¹ * g_den_loc))
              = (MvPolynomial.C cDen * (MvPolynomial.C cDen⁻¹ * g_den_loc)) *
                (∑ r ∈ Finset.range (e x), ((-1) * v_den) ^ r) := by ring
            _ = g_den_loc * (∑ r ∈ Finset.range (e x), ((-1) * v_den) ^ r) := by rw [hC]
        rw [← hmul, hgeom]
        ring
      rw [hgeom2]
      refine (Ia ^ (e x)).neg_mem ?_
      rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hv_den_mem (e x)))
    have hcomap_pow_Px : ∀ n : ℕ, (Px.comap eUi.toRingHom) ^ n = (Px ^ n).comap eUi.toRingHom := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ, ih]
        refine le_antisymm
          (Ideal.mul_le.mpr fun a ha b hb => Ideal.mem_comap.mpr
            (by rw [map_mul]; exact Ideal.mul_mem_mul (Ideal.mem_comap.mp ha) (Ideal.mem_comap.mp hb))) ?_
        intro x hx
        rw [Ideal.mem_comap] at hx
        have hmem_map : eUi.toRingHom x ∈
            Ideal.map eUi.toRingHom ((Px ^ n).comap eUi.toRingHom * Px.comap eUi.toRingHom) := by
          rw [Ideal.map_mul, Ideal.map_comap_of_surjective eUi.toRingHom eUi.surjective,
            Ideal.map_comap_of_surjective eUi.toRingHom eUi.surjective]
          exact hx
        obtain ⟨y, hy_mem, hy_eq⟩ := (Ideal.mem_map_iff_of_surjective _ eUi.surjective).mp hmem_map
        have hyx : y = x := eUi.injective hy_eq
        exact hyx ▸ hy_mem
    let u_den : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k := MvPolynomial.C cDen⁻¹ * g_den_loc
    let Q_loc : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k :=
      MvPolynomial.C cDen⁻¹ * (g_num_loc * w_den)
    have hQ_approx_W : (PN k N).germOs Ui x.1 (hxUi x) (eUi Q_loc) - W_x ∈
        IsLocalRing.maximalIdeal ((PN k N).Os x.1) ^ (e x) := by
      have huw_mem : u_den * w_den - 1 ∈ Ia ^ (e x) := by
        have heq : u_den * w_den - 1 = MvPolynomial.C cDen⁻¹ * (g_den_loc * w_den - MvPolynomial.C cDen) := by
          dsimp only [u_den]
          rw [mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hg_den_nz, map_one]
        rw [heq]
        exact Ideal.mul_mem_left _ _ hw_den_inv
      have h1 : eUi (u_den * w_den - 1) ∈ Px ^ (e x) := by
        have h2 : eUi (u_den * w_den - 1) ∈ Ideal.map eUi.toRingHom ((Px ^ (e x)).comap eUi.toRingHom) := by
          rw [← hcomap_pow_Px (e x), ← hIa_eq_Px]; exact Ideal.mem_map_of_mem _ huw_mem
        rwa [Ideal.map_comap_of_surjective eUi.toRingHom eUi.surjective] at h2
      have hstep1_os : (PN k N).germOs Ui x.1 (hxUi x) (eUi u_den) *
          (PN k N).germOs Ui x.1 (hxUi x) (eUi w_den) - 1 ∈
          IsLocalRing.maximalIdeal ((PN k N).Os x.1) ^ (e x) := by
        have heq : (PN k N).germOs Ui x.1 (hxUi x) (eUi (u_den * w_den - 1)) =
            (PN k N).germOs Ui x.1 (hxUi x) (eUi u_den) *
              (PN k N).germOs Ui x.1 (hxUi x) (eUi w_den) - 1 := by
          simp only [map_sub, map_mul, map_one]
        rw [← heq]
        exact hmap_pow (e x) (Ideal.mem_map_of_mem _ h1)
      have hu_den_Px : eUi (u_den - 1) ∈ Px := by
        have h2 : u_den - 1 ∈ Px.comap eUi.toRingHom := by rw [← hIa_eq_Px]; exact hv_den_mem
        exact Ideal.mem_comap.mp h2
      have hu_u : IsUnit ((PN k N).germOs Ui x.1 (hxUi x) (eUi u_den)) := by
        have hm_u : (PN k N).germOs Ui x.1 (hxUi x) (eUi (u_den - 1)) ∈
            IsLocalRing.maximalIdeal ((PN k N).Os x.1) := hmap_px _ hu_den_Px
        let mu : (PN k N).Os x.1 := (PN k N).germOs Ui x.1 (hxUi x) (eUi u_den) - 1
        have hmu_eq : (PN k N).germOs Ui x.1 (hxUi x) (eUi (u_den - 1)) = mu := by
          dsimp only [mu]; simp only [map_sub, map_one]
        have hmu_m : mu ∈ IsLocalRing.maximalIdeal ((PN k N).Os x.1) := hmu_eq ▸ hm_u
        have h1u : IsUnit (1 + mu) := by
          by_contra hnu
          have h1m : 1 + mu ∈ IsLocalRing.maximalIdeal ((PN k N).Os x.1) := (IsLocalRing.mem_maximalIdeal _).mpr hnu
          have htop : (1 : (PN k N).Os x.1) ∈ IsLocalRing.maximalIdeal ((PN k N).Os x.1) := by
            have hneg : -mu ∈ IsLocalRing.maximalIdeal ((PN k N).Os x.1) :=
              (IsLocalRing.maximalIdeal ((PN k N).Os x.1)).neg_mem hmu_m
            have hadd := Ideal.add_mem _ h1m hneg
            rw [show (1 + mu) + -mu = (1 : (PN k N).Os x.1) by ring] at hadd
            exact hadd
          exact (IsLocalRing.maximalIdeal.isMaximal ((PN k N).Os x.1)).ne_top
            (Ideal.eq_top_of_isUnit_mem _ htop isUnit_one)
        have heq_u : (PN k N).germOs Ui x.1 (hxUi x) (eUi u_den) = 1 + mu := by
          dsimp only [mu]; ring
        rw [heq_u]; exact h1u
      have hstep1_div : (PN k N).germOs Ui x.1 (hxUi x) (eUi w_den) - hu_u.unit⁻¹.val ∈
          IsLocalRing.maximalIdeal ((PN k N).Os x.1) ^ (e x) := by
        have heq : (PN k N).germOs Ui x.1 (hxUi x) (eUi w_den) - hu_u.unit⁻¹.val =
            hu_u.unit⁻¹.val * ((PN k N).germOs Ui x.1 (hxUi x) (eUi u_den) *
              (PN k N).germOs Ui x.1 (hxUi x) (eUi w_den) - 1) := by
          have hinv : hu_u.unit⁻¹.val * (PN k N).germOs Ui x.1 (hxUi x) (eUi u_den) = 1 :=
            Units.inv_mul hu_u.unit
          rw [mul_sub, mul_one, ← mul_assoc, hinv, one_mul]
        rw [heq]
        exact Ideal.mul_mem_left _ _ hstep1_os
      have hQ_eq : (PN k N).germOs Ui x.1 (hxUi x) (eUi Q_loc) - W_x =
          (PN k N).germOs Ui x.1 (hxUi x) (eUi (MvPolynomial.C cDen⁻¹)) *
            (PN k N).germOs Ui x.1 (hxUi x) g_num_t *
            ((PN k N).germOs Ui x.1 (hxUi x) (eUi w_den) - hu_u.unit⁻¹.val) := by
        have hQ_l : (PN k N).germOs Ui x.1 (hxUi x) (eUi Q_loc) =
            (PN k N).germOs Ui x.1 (hxUi x) (eUi (MvPolynomial.C cDen⁻¹)) *
              (PN k N).germOs Ui x.1 (hxUi x) g_num_t *
              (PN k N).germOs Ui x.1 (hxUi x) (eUi w_den) := by
          dsimp only [Q_loc, g_num_loc]
          rw [map_mul, map_mul, map_mul, eUi.apply_symm_apply, map_mul, mul_assoc]
        have hW_r : W_x = (PN k N).germOs Ui x.1 (hxUi x) (eUi (MvPolynomial.C cDen⁻¹)) *
            (PN k N).germOs Ui x.1 (hxUi x) g_num_t * hu_u.unit⁻¹.val := by
          have hu_spec : hu_u.unit.val =
              (PN k N).germOs Ui x.1 (hxUi x) (eUi (MvPolynomial.C cDen⁻¹)) *
                (PN k N).germOs Ui x.1 (hxUi x) g_den_t := by
            rw [IsUnit.unit_spec hu_u]
            dsimp only [u_den, g_den_loc]
            rw [map_mul, eUi.apply_symm_apply, map_mul]
          have h1 : (PN k N).germOs Ui x.1 (hxUi x) (eUi (MvPolynomial.C cDen⁻¹)) *
              (PN k N).germOs Ui x.1 (hxUi x) g_num_t = hu_u.unit.val * W_x := by
            rw [hu_spec, ← hg_at']; ring
          rw [h1, mul_comm hu_u.unit.val W_x, mul_assoc, Units.mul_inv, mul_one]
        rw [hQ_l, hW_r]
        ring
      rw [hQ_eq]
      exact Ideal.mul_mem_left _ _ hstep1_div
    -- Exact homogeneous Taylor decomposition via shift(p) = p(X + a)
    let shift : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k →+* MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k :=
      (MvPolynomial.aeval (fun l : { l : Fin (N + 1) // l ≠ ix x } => MvPolynomial.X l + MvPolynomial.C (ax l))).toRingHom
    have haeval_shift : ∀ p : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k,
        MvPolynomial.aeval Y_loc (shift p) = p := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simp [shift]
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X p₁ l ih =>
        rw [map_mul, map_mul, ih]
        congr 1
        simp only [Y_loc, shift, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add,
          MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, sub_add_cancel]
    let sQ : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k := shift Q_loc
    let D_Q : ℕ := sQ.totalDegree
    let p_hom : ℕ → MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k := fun j =>
      ∑ m0 ∈ sQ.support.filter (fun m0 => m0.sum (fun _ c => c) = j),
        MvPolynomial.monomial m0 (MvPolynomial.coeff m0 sQ)
    have hp_hom : ∀ j : ℕ, (p_hom j).IsHomogeneous j := fun j d hd => by
      have hne : (p_hom j).coeff d ≠ 0 := hd
      by_contra hdeg_ne
      apply hne
      dsimp only [p_hom]
      refine (MvPolynomial.coeff_sum (sQ.support.filter (fun m0 => m0.sum (fun _ c => c) = j))
        (fun m0 => MvPolynomial.monomial m0 (MvPolynomial.coeff m0 sQ)) d).trans ?_
      apply Finset.sum_eq_zero
      intro m0 hm0
      rw [MvPolynomial.coeff_monomial]
      have hm_deg : m0.sum (fun _ c => c) = j := (Finset.mem_filter.mp hm0).2
      split_ifs with heq
      · exact (hdeg_ne (by simpa [Finsupp.weight_apply, Finsupp.sum] using heq ▸ hm_deg)).elim
      · rfl
    have hsum_p_hom : ∑ j ∈ Finset.range (D_Q + 1), p_hom j = sQ := by
      ext d
      rw [MvPolynomial.coeff_sum]
      by_cases hmem : d ∈ sQ.support
      · have hd_le : d.sum (fun _ c => c) ≤ D_Q := MvPolynomial.le_totalDegree hmem
        rw [Finset.sum_eq_single (d.sum (fun _ c => c))]
        · dsimp only [p_hom]
          rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d]
          · rw [MvPolynomial.coeff_monomial]; simp only [↓reduceIte]
          · intro m0 _ hmd; rw [MvPolynomial.coeff_monomial]; simp only [hmd, ↓reduceIte]
          · intro hnot
            rw [MvPolynomial.coeff_monomial]; simp only [↓reduceIte]
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨hmem, rfl⟩)
        · intro j _ hjne
          dsimp only [p_hom]
          rw [MvPolynomial.coeff_sum]
          apply Finset.sum_eq_zero
          intro m0 hm0
          rw [MvPolynomial.coeff_monomial]
          split_ifs with heq
          · subst heq; exact (hjne (Finset.mem_filter.mp hm0).2.symm).elim
          · rfl
        · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hd_le))).elim
      · trans (0 : k)
        · apply Finset.sum_eq_zero
          intro j _
          dsimp only [p_hom]
          rw [MvPolynomial.coeff_sum]
          apply Finset.sum_eq_zero
          intro m0 hm0
          rw [MvPolynomial.coeff_monomial]
          split_ifs with heq
          · subst heq; exact (hmem (Finset.mem_filter.mp hm0).1).elim
          · rfl
        · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    have hY_aeval_mem : ∀ (n : ℕ) (g : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k),
        (∀ m0 ∈ g.support, n ≤ m0.sum (fun _ c => c)) →
        MvPolynomial.aeval Y_loc g ∈ Ia ^ n := by
      intro n g hg
      rw [g.as_sum, map_sum]
      refine Ideal.sum_mem _ fun m0 hm0 => ?_
      · have hdeg0 : n ≤ m0.sum (fun _ c => c) := hg m0 hm0
        have hmon : (MvPolynomial.monomial m0 (MvPolynomial.coeff m0 g) : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k) =
            MvPolynomial.C (MvPolynomial.coeff m0 g) * ∏ l : { l : Fin (N + 1) // l ≠ ix x }, (MvPolynomial.X l) ^ (m0 l) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rw [hmon, map_mul, map_prod]
        have hC : MvPolynomial.aeval Y_loc (MvPolynomial.C (MvPolynomial.coeff m0 g)) =
            MvPolynomial.C (MvPolynomial.coeff m0 g) := by
          rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        rw [hC]
        refine Ideal.mul_mem_left _ _ ?_
        have hprod_pow : (∏ l : { l : Fin (N + 1) // l ≠ ix x },
            MvPolynomial.aeval Y_loc ((MvPolynomial.X l : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k) ^ m0 l)) ∈
            Ia ^ (∑ l : { l : Fin (N + 1) // l ≠ ix x }, m0 l) := by
          have hgen : ∀ (T : Finset { l : Fin (N + 1) // l ≠ ix x }),
              (∏ l ∈ T, MvPolynomial.aeval Y_loc
                ((MvPolynomial.X l : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k) ^ m0 l)) ∈
                Ia ^ (∑ l ∈ T, m0 l) := fun T => by
            induction T using Finset.induction with
            | empty => simp
            | @insert l T' hl ih =>
              rw [Finset.prod_insert hl, Finset.sum_insert hl, pow_add]
              refine Ideal.mul_mem_mul ?_ ih
              rw [map_pow, MvPolynomial.aeval_X]
              exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self l)) (m0 l)
          exact hgen Finset.univ
        have hle_pow : Ia ^ (∑ l : { l : Fin (N + 1) // l ≠ ix x }, m0 l) ≤ Ia ^ n := by
          have hsum0 : m0.sum (fun _ c => c) = ∑ l : { l : Fin (N + 1) // l ≠ ix x }, m0 l :=
            Finsupp.sum_fintype m0 (fun _ c => c) (fun _ => rfl)
          rw [hsum0] at hdeg0
          exact Ideal.pow_le_pow_right hdeg0
        exact hle_pow hprod_pow
    have hQ_tail_mem : Q_loc - ∑ j ∈ Finset.range (d + 1), MvPolynomial.aeval Y_loc (p_hom j) ∈ Ia ^ (e x) := by
      have hQ_sum : Q_loc = ∑ j ∈ Finset.range (D_Q + 1), MvPolynomial.aeval Y_loc (p_hom j) := by
        rw [← map_sum, hsum_p_hom, haeval_shift]
      have hlow_sum : ∀ N0 : ℕ, d ≤ N0 →
          ∑ j ∈ Finset.range (d + 1), MvPolynomial.aeval Y_loc (p_hom j) =
          ∑ j ∈ Finset.range (N0 + 1), if j ≤ d then MvPolynomial.aeval Y_loc (p_hom j) else 0 := fun N0 => by
        induction N0 with
        | zero =>
          intro hd0
          have hdz : d = 0 := Nat.eq_zero_of_le_zero hd0
          rw [hdz]
          simp
        | succ N0 ih =>
          intro hdN
          by_cases hEq : d = N0 + 1
          · rw [hEq]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j ≤ N0 + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp only [hj', ↓reduceIte]
          · have hdN0 : d ≤ N0 := by omega
            have hgt : ¬ (N0 + 1 ≤ d) := by omega
            rw [ih hdN0]
            conv_rhs => rw [Finset.sum_range_succ (n := N0 + 1)]
            simp [hgt]
      let M0 : ℕ := max d D_Q
      have hQ_max : Q_loc = ∑ j ∈ Finset.range (M0 + 1), MvPolynomial.aeval Y_loc (p_hom j) := by
        rw [hQ_sum]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right d D_Q))) ?_
        intro j hj hnot
        have hj_gt : D_Q < j := by
          rw [Finset.mem_range] at hj hnot; omega
        have hj0 : MvPolynomial.aeval Y_loc (p_hom j) = 0 := by
          have hcz : p_hom j = 0 := by
            ext m0
            dsimp only [p_hom]
            refine (MvPolynomial.coeff_sum (sQ.support.filter (fun m1 => m1.sum (fun _ c => c) = j))
              (fun m1 => MvPolynomial.monomial m1 (MvPolynomial.coeff m1 sQ)) m0).trans ?_
            simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
            refine Finset.sum_eq_zero fun m1 hm1 => ?_
            rw [MvPolynomial.coeff_monomial]
            split_ifs with heq
            · subst heq
              by_contra hne
              have hmem_sQ : m1 ∈ sQ.support := MvPolynomial.mem_support_iff.mpr (by simpa using hne)
              have hle_DQ : m1.sum (fun _ c => c) ≤ D_Q := MvPolynomial.le_totalDegree hmem_sQ
              have hm1_eq : m1.sum (fun _ c => c) = j := (Finset.mem_filter.mp hm1).2
              omega
            · rfl
          rw [hcz, map_zero]
        exact hj0
      have htail_eq : Q_loc - ∑ j ∈ Finset.range (d + 1), MvPolynomial.aeval Y_loc (p_hom j) =
          ∑ j ∈ Finset.range (M0 + 1), if d + 1 ≤ j then MvPolynomial.aeval Y_loc (p_hom j) else 0 := by
        rw [hQ_max, hlow_sum M0 (le_max_left d D_Q), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> first | omega | ring
      have hIa_pow : Ia ^ (e x) = Ia ^ (d + 1) := congrArg (Ia ^ ·) (by dsimp only [d]; have := he_pos x; omega)
      rw [htail_eq, hIa_pow]
      refine Ideal.sum_mem _ fun j _ => ?_
      split_ifs with hdj
      · refine hY_aeval_mem (d + 1) (p_hom j) fun m0 hm0 => ?_
        have hdeg : m0.sum (fun _ c => c) = j := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using hp_hom j (MvPolynomial.mem_support_iff.mp hm0)
        omega
      · exact Ideal.zero_mem _
    have hcomp_hom : ∀ {n : ℕ} (p : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k),
        p.IsHomogeneous n → (MvPolynomial.aeval Z_hom p).IsHomogeneous n := by
      intro n p hp
      rw [p.as_sum, map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m0 hm0 => ?_
      · have hdeg : m0.sum (fun _ c => c) = n := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hm0)
        have hmon : (MvPolynomial.monomial m0 (MvPolynomial.coeff m0 p) : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k) =
            MvPolynomial.C (MvPolynomial.coeff m0 p) * ∏ l : { l : Fin (N + 1) // l ≠ ix x }, (MvPolynomial.X l) ^ (m0 l) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rw [hmon, map_mul, map_prod]
        have h1 : (MvPolynomial.aeval Z_hom (MvPolynomial.C (MvPolynomial.coeff m0 p))).IsHomogeneous 0 := by
          rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          exact MvPolynomial.isHomogeneous_C _ _
        have h2 : (MvPolynomial.aeval Z_hom (∏ l : { l : Fin (N + 1) // l ≠ ix x },
            (MvPolynomial.X l : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k) ^ m0 l)).IsHomogeneous n := by
          have hprod : (MvPolynomial.aeval Z_hom (∏ l : { l : Fin (N + 1) // l ≠ ix x },
              (MvPolynomial.X l : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k) ^ m0 l)).IsHomogeneous
              (∑ l : { l : Fin (N + 1) // l ≠ ix x }, m0 l * 1) := by
            rw [map_prod]
            refine MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun l => m0 l * 1) fun l _ => ?_
            rw [map_pow, MvPolynomial.aeval_X]
            simpa using (hZ_hom l).pow (m0 l)
          have hsum_eq : (∑ l : { l : Fin (N + 1) // l ≠ ix x }, m0 l * 1) = n := by
            have hsum0 : m0.sum (fun _ c => c) = ∑ l : { l : Fin (N + 1) // l ≠ ix x }, m0 l :=
              Finsupp.sum_fintype m0 (fun _ c => c) (fun _ => rfl)
            rw [← hdeg, hsum0]; exact Finset.sum_congr rfl fun _ _ => mul_one _
          rwa [hsum_eq] at hprod
        simpa [zero_add] using h1.mul h2
    let U_poly : MvPolynomial (Fin (N + 1)) k :=
      ∑ j ∈ Finset.range (d + 1), (F_x * (L_pad ^ (m - degF - j))) * MvPolynomial.aeval Z_hom (p_hom j)
    have hU_hom : U_poly.IsHomogeneous m := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => ?_
      have hjd : j ≤ d := by rw [Finset.mem_range] at hj; omega
      have hterm : ((F_x * (L_pad ^ (m - degF - j))) * MvPolynomial.aeval Z_hom (p_hom j)).IsHomogeneous
          ((degF + (m - degF - j) * 1) + j) :=
        (hF_hom.mul (by simpa [one_mul] using hLpad_hom.pow (m - degF - j))).mul (hcomp_hom (p_hom j) (hp_hom j))
      have hdeg_eq : (degF + (m - degF - j) * 1) + j = m := by omega
      rwa [hdeg_eq] at hterm
    obtain ⟨u, hu⟩ := exists_powModSec_of_hom k U_poly hU_hom
    refine ⟨u, ?_, ?_⟩
    · rw [hu x.1]
      have hFxQ_eq : MvPolynomial.eval₂Hom ((πPN k N).spStalk x.1) (fun i => PSpace.relX (Sp k) i x.1) U_poly =
          (relXOs (ix x)) ^ m *
            (PN k N).germOs Ui x.1 (hxUi x) (eUi (invPoly * ∑ j ∈ Finset.range (d + 1), MvPolynomial.aeval Y_loc (p_hom j))) := by
        dsimp only [U_poly]
        rw [map_sum, map_mul, map_sum, map_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjd : j ≤ d := by rw [Finset.mem_range] at hj; omega
        rw [map_mul, map_mul, map_pow]
        have hLp : MvPolynomial.eval₂Hom ((πPN k N).spStalk x.1) (fun i => PSpace.relX (Sp k) i x.1) L_pad =
            relXOs (ix x) := by
          dsimp only [L_pad, relXOs]; rw [MvPolynomial.eval₂Hom_X']
        rw [hLp, hF_eq]
        have heval_pj : MvPolynomial.eval₂Hom ((πPN k N).spStalk x.1) (fun i => PSpace.relX (Sp k) i x.1)
            (MvPolynomial.aeval Z_hom (p_hom j)) =
            (relXOs (ix x)) ^ j * (PN k N).germOs Ui x.1 (hxUi x) (eUi (MvPolynomial.aeval Y_loc (p_hom j))) := by
          have hmon_pow : ∀ (p : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k),
              p.IsHomogeneous j →
              MvPolynomial.eval₂Hom ((πPN k N).spStalk x.1) (fun i => PSpace.relX (Sp k) i x.1)
                (MvPolynomial.aeval Z_hom p) =
              (relXOs (ix x)) ^ j * (PN k N).germOs Ui x.1 (hxUi x) (eUi (MvPolynomial.aeval Y_loc p)) := fun p hp => by
            conv_lhs => rw [p.as_sum, map_sum, map_sum]
            conv_rhs => rw [p.as_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m0 hm0 => ?_
            have hdeg : m0.sum (fun _ c => c) = j := by
              simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hm0)
            have hmon : (MvPolynomial.monomial m0 (MvPolynomial.coeff m0 p) : MvPolynomial { l : Fin (N + 1) // l ≠ ix x } k) =
                MvPolynomial.C (MvPolynomial.coeff m0 p) * ∏ l : { l : Fin (N + 1) // l ≠ ix x }, (MvPolynomial.X l) ^ (m0 l) := by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
            rw [hmon, map_mul, map_prod, map_mul, map_prod, map_mul, map_prod]
            simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
              MvPolynomial.eval₂Hom_C, map_pow]
            rw [hsp_eq_germ]
            simp_rw [hZ_eval, mul_pow]
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
            have hsum0 : ∑ l : { l : Fin (N + 1) // l ≠ ix x }, m0 l = j := by
              rw [← Finsupp.sum_fintype m0 (fun _ c => c) (fun _ => rfl)]; exact hdeg
            rw [hsum0]
            simp only [map_mul, map_prod, map_pow]
            ring
          exact hmon_pow (p_hom j) (hp_hom j)
        rw [heval_pj]
        calc ((relXOs (ix x)) ^ degF * (PN k N).germOs Ui x.1 (hxUi x) (eUi invPoly)) *
              (relXOs (ix x)) ^ (m - degF - j) *
              ((relXOs (ix x)) ^ j * (PN k N).germOs Ui x.1 (hxUi x) (eUi (MvPolynomial.aeval Y_loc (p_hom j))))
            = ((relXOs (ix x)) ^ degF * (relXOs (ix x)) ^ (m - degF - j) * (relXOs (ix x)) ^ j) *
              ((PN k N).germOs Ui x.1 (hxUi x) (eUi invPoly) *
                (PN k N).germOs Ui x.1 (hxUi x) (eUi (MvPolynomial.aeval Y_loc (p_hom j)))) := by ring
          _ = (relXOs (ix x)) ^ m *
              ((PN k N).germOs Ui x.1 (hxUi x) (eUi invPoly) *
                (PN k N).germOs Ui x.1 (hxUi x) (eUi (MvPolynomial.aeval Y_loc (p_hom j)))) := by
                  rw [← pow_add, ← pow_add]; congr 2; omega
      have hrem_Px : eUi (invPoly * (∑ j ∈ Finset.range (d + 1), MvPolynomial.aeval Y_loc (p_hom j) - Q_loc)) ∈ Px ^ (e x) := by
        have hmem_Ia : invPoly * (∑ j ∈ Finset.range (d + 1), MvPolynomial.aeval Y_loc (p_hom j) - Q_loc) ∈ Ia ^ (e x) := by
          have : invPoly * (∑ j ∈ Finset.range (d + 1), MvPolynomial.aeval Y_loc (p_hom j) - Q_loc) =
              -(invPoly * (Q_loc - ∑ j ∈ Finset.range (d + 1), MvPolynomial.aeval Y_loc (p_hom j))) := by ring
          rw [this]
          exact (Ia ^ (e x)).neg_mem (Ideal.mul_mem_left _ _ hQ_tail_mem)
        rw [hIa_eq_Px] at hmem_Ia
        have h2' : eUi (invPoly * (∑ j ∈ Finset.range (d + 1), MvPolynomial.aeval Y_loc (p_hom j) - Q_loc)) ∈
            Ideal.map eUi.toRingHom ((Px ^ (e x)).comap eUi.toRingHom) := by
          rw [← hcomap_pow_Px (e x)]; exact Ideal.mem_map_of_mem _ hmem_Ia
        rwa [Ideal.map_comap_of_surjective eUi.toRingHom eUi.surjective] at h2'
      have hrem_max : (PN k N).germOs Ui x.1 (hxUi x) (eUi (invPoly * (∑ j ∈ Finset.range (d + 1), MvPolynomial.aeval Y_loc (p_hom j) - Q_loc))) ∈
          IsLocalRing.maximalIdeal ((PN k N).Os x.1) ^ (e x) :=
        hmap_pow (e x) (Ideal.mem_map_of_mem _ hrem_Px)
      let evU : (PN k N).Os x.1 := MvPolynomial.eval₂Hom ((πPN k N).spStalk x.1) (fun i => PSpace.relX (Sp k) i x.1) U_poly
      let gI : (PN k N).Os x.1 := (PN k N).germOs Ui x.1 (hxUi x) (eUi invPoly)
      let gQ : (PN k N).Os x.1 := (PN k N).germOs Ui x.1 (hxUi x) (eUi Q_loc)
      let gS : (PN k N).Os x.1 := (PN k N).germOs Ui x.1 (hxUi x) (eUi (∑ j ∈ Finset.range (d + 1), MvPolynomial.aeval Y_loc (p_hom j)))
      let gR : (PN k N).Os x.1 := (PN k N).germOs Ui x.1 (hxUi x) (eUi (invPoly * (∑ j ∈ Finset.range (d + 1), MvPolynomial.aeval Y_loc (p_hom j) - Q_loc)))
      have hdiff_eq : evU - a_st x = (relXOs (ix x)) ^ m * (gR + gI * (gQ - W_x)) := by
        have hu_W : ((relXOs (ix x)) ^ m * gI) * W_x = a_st x := by
          dsimp only [W_x, gI]
          have h1 : ((relXOs (ix x)) ^ m * (PN k N).germOs Ui x.1 (hxUi x) (eUi invPoly)) * u_inv_unit⁻¹.val = 1 :=
            Units.mul_inv u_inv_unit
          calc ((relXOs (ix x)) ^ m * (PN k N).germOs Ui x.1 (hxUi x) (eUi invPoly)) * (u_inv_unit⁻¹.val * a_st x)
              = (((relXOs (ix x)) ^ m * (PN k N).germOs Ui x.1 (hxUi x) (eUi invPoly)) * u_inv_unit⁻¹.val) * a_st x := by ring
            _ = 1 * a_st x := by rw [h1]
            _ = a_st x := one_mul _
        have hrem_eq : gR = gI * (gS - gQ) := by
          dsimp only [gR, gI, gS, gQ]
          simp only [map_sub, map_mul]
        have hev_eq : evU = (relXOs (ix x)) ^ m * (gI * gS) := by
          dsimp only [evU, gI, gS]
          rw [hFxQ_eq]
          simp only [map_mul]
        rw [hev_eq, hrem_eq, ← hu_W]
        ring
      have hdiff_mem : evU - a_st x ∈ IsLocalRing.maximalIdeal ((PN k N).Os x.1) ^ (e x) := by
        rw [hdiff_eq]
        exact Ideal.mul_mem_left _ _
          (Ideal.add_mem _ hrem_max (Ideal.mul_mem_left _ _ hQ_approx_W))
      have hdiff_smul : (evU - a_st x) • σ.app x.1 () = 0 :=
        he_kill x (evU - a_st x) hdiff_mem (σ.app x.1 ())
      have hu_self : evU • σ.app x.1 () = t.app x.1 () := by
        rw [sub_smul, sub_eq_zero] at hdiff_smul
        rw [hdiff_smul, ha_st x]
      exact hu_self
    · intro y hyx
      have hy_er : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩
      rw [hu y.1]
      have hU_div : ∃ Qp : MvPolynomial (Fin (N + 1)) k, U_poly = (L ⟨y, hyx⟩ ^ e y) * Qp := by
        refine ⟨(∏ z ∈ (Finset.univ.erase x).erase y, L_ext z ^ e z) *
          (∑ j ∈ Finset.range (d + 1), (L_pad ^ (m - degF - j)) * MvPolynomial.aeval Z_hom (p_hom j)), ?_⟩
        dsimp only [U_poly, F_x]
        rw [← Finset.mul_prod_erase (Finset.univ.erase x) (fun z => L_ext z ^ e z) hy_er]
        dsimp only [L_ext]
        rw [dite_eq_right (fun h => hyx h), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      obtain ⟨Qp, hQp⟩ := hU_div
      rw [hQp, map_mul, map_pow]
      have hL_y_eval : MvPolynomial.eval₂Hom ((πPN k N).spStalk y.1) (fun i => PSpace.relX (Sp k) i y.1) (L ⟨y, hyx⟩) =
          powModVal k 1 ((O1N k N ^ (1 : ℤ)).sectionOfReg (PSpace.poly (L ⟨y, hyx⟩)) (PSpace.reg_poly (hL_hom ⟨y, hyx⟩))) y.1 := by
        change _ = powModVal k ((1 : ℕ) : ℤ) ((PSpace.relO1 (Sp k) (Fin (N + 1)) ^ (1 : ℕ)).sectionOfReg (PSpace.poly (L ⟨y, hyx⟩)) (PSpace.reg_poly (hL_hom ⟨y, hyx⟩))) y.1
        exact (powModVal_sectionOfReg_poly k (L ⟨y, hyx⟩) (hL_hom ⟨y, hyx⟩) y.1).symm
      rw [hL_y_eval]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hL_y0 ⟨y, hyx⟩) (e y))
  choose u_x hu_x_self hu_x_other using hex_ux
  refine ⟨∑ x : pts', u_x x, ?_⟩
  have heval_sum : evalQSec k Q m σ (∑ x : pts', u_x x) = ∑ x : pts', evalQSec k Q m σ (u_x x) := by
    have hgen : ∀ T : Finset pts', evalQSec k Q m σ (∑ x ∈ T, u_x x) = ∑ x ∈ T, evalQSec k Q m σ (u_x x) := fun T => by
      induction T using Finset.induction with
      | empty => simp [evalQSec_zero]
      | @insert x T' hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, evalQSec_add, ih]
    exact hgen Finset.univ
  rw [heval_sum]
  apply Sheets.Hom.ext
  funext z _
  by_cases hz : z ∈ pts
  · by_cases hz' : z ∈ pts'
    · have hsum_val : (∑ x : pts', evalQSec k Q m σ (u_x x)).app z () =
          ∑ x : pts', powModVal k (m : ℤ) (u_x x) z • σ.app z () := by
        have hgen : ∀ (T : Finset pts'),
            (∑ x ∈ T, evalQSec k Q m σ (u_x x)).app z () =
              ∑ x ∈ T, powModVal k (m : ℤ) (u_x x) z • σ.app z () := by
          intro T
          induction T using Finset.induction with
          | empty => simp
          | @insert x T' hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx]
            change (evalQSec k Q m σ (u_x x) + ∑ y ∈ T', evalQSec k Q m σ (u_x y)).app z () = _
            simp only [Sheets.Hom.add_app, Pi.add_apply, evalQSec_apply, ih]
        exact hgen Finset.univ
      rw [hsum_val]
      rw [Finset.sum_eq_single (⟨z, hz'⟩ : pts')]
      · exact hu_x_self ⟨z, hz'⟩
      · intro x _ hxz
        have hmem := hu_x_other x ⟨z, hz'⟩ (fun h => hxz (Subtype.ext (congrArg Subtype.val h).symm))
        rw [he_kill ⟨z, hz'⟩ _ hmem (σ.app z ())]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hz0 : ∀ v : Q z, v = 0 := fun v => @Subsingleton.elim (Q z) (hsupp' z hz') v 0
      have hsum_val : (∑ x : pts', evalQSec k Q m σ (u_x x)).app z () =
          ∑ x : pts', powModVal k (m : ℤ) (u_x x) z • σ.app z () := by
        have hgen : ∀ (T : Finset pts'),
            (∑ x ∈ T, evalQSec k Q m σ (u_x x)).app z () =
              ∑ x ∈ T, powModVal k (m : ℤ) (u_x x) z • σ.app z () := by
          intro T
          induction T using Finset.induction with
          | empty => simp
          | @insert x T' hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx]
            change (evalQSec k Q m σ (u_x x) + ∑ y ∈ T', evalQSec k Q m σ (u_x y)).app z () = _
            simp only [Sheets.Hom.add_app, Pi.add_apply, evalQSec_apply, ih]
        exact hgen Finset.univ
      rw [hsum_val, hz0 (t.app z ())]
      exact Finset.sum_eq_zero fun x _ => hz0 _
  · have hz0 : ∀ v : Q z, v = 0 := fun v => @Subsingleton.elim (Q z) (hsupp z hz) v 0
    have hsum_val : (∑ x : pts', evalQSec k Q m σ (u_x x)).app z () =
        ∑ x : pts', powModVal k (m : ℤ) (u_x x) z • σ.app z () := by
      have hgen : ∀ (T : Finset pts'),
          (∑ x ∈ T, evalQSec k Q m σ (u_x x)).app z () =
            ∑ x ∈ T, powModVal k (m : ℤ) (u_x x) z • σ.app z () := by
        intro T
        induction T using Finset.induction with
        | empty => simp
        | @insert x T' hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx]
          change (evalQSec k Q m σ (u_x x) + ∑ y ∈ T', evalQSec k Q m σ (u_x y)).app z () = _
          simp only [Sheets.Hom.add_app, Pi.add_apply, evalQSec_apply, ih]
      exact hgen Finset.univ
    rw [hsum_val, hz0 (t.app z ())]
    exact Finset.sum_eq_zero fun x _ => hz0 _

end DML.BoundedFamilyMain.CurveVanish
