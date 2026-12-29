module

public import RaySimple
public import RayOrder
public import RayReflection

/-! The vertex of a preserved pencil has full first-step order. Test
a target line on a ray mapping to a different line. Each local prime
factor cuts the ray simply, so order on the ray detects order in the
plane. -/
@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical DML.Ramification

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {p : space K}
open IsLocalRing

variable {f : space K ⟶ space K} [IsFinite f] [IsDominant f] {d : ℕ}
    (hc : IsClosed {p}) (h : Pencil f p d) (hfix : f p = p)

include hc h

theorem distinct_image_line (m : Line K) (hm : p ∈ m.carrier) :
    ∃ l : Line K, p ∈ l.carrier ∧ f '' l.carrier ≠ m.carrier := by
  obtain ⟨k,hk,hne⟩ := other_direction hc m hm
  obtain ⟨y,hy,hy',hcy⟩ := k.second_image hc hk
  obtain ⟨x,hx⟩ := f.surjective y
  subst y
  obtain ⟨l,⟨hl,_⟩,hx⟩ := line_above_point h hc k hk x hcy hy' hy
  exact ⟨l,hl,fun he => hne (m.pair_unique k hc hy'.symm hm
    (he.le (mem_image_of_mem _ hx)) hk hy)⟩

theorem pencil_form_order (hf : f ≫ base K = base K) (hd : 0 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (u : PencilFrame p) {α β : K} (hne : α ≠ 0 ∨ β ≠ 0) :
    germ f p hfix (u.form α β p) ∈ maximalIdeal ((space K).Os p)^d := by
  have := integral K
  have := (base K).isRegularLocalRing p
  have := IsRegularLocalRing.uniqueFactorizationMonoid ((space K).Os p)
  obtain ⟨m,hm,he⟩ := u.line hne
  obtain ⟨l,hl,hdiff⟩ := distinct_image_line hc h m hm
  obtain ⟨z,hz⟩ := (show p ∈ range l.incl from hl)
  have := l.closed_immersion
  have := Line.integral_source K
  have hzc := IntegralFibers.reflects_closed l.incl z (show IsClosed {l.incl z} by rwa [hz])
  have := (Line.source_smooth K).smooth
  have := (lineBase K).isRegularLocalRing z
  have hdim := (lineBase K).rdim_eq z
  rw [(Line.source_smooth K).rdim,height_zero_of_closed hzc,zero_add,
    Scheme.coheight_of_regular] at hdim
  have := dvr_of_embedding_dim ((source K).Os z) (Nat.cast_injective (R := ℕ∞) hdim.symm)
  let ψ := l.incl.mapOs' z p hz
  let s := germ f p hfix (u.form α β p)
  have hψ : IsLocalHom ψ := linePsi_isLocalHom l z p hz
  have heq : ψ s = (l.incl ≫ f).rawMap (u.form α β) z := by
    unfold s ψ
    rw [germ_on_raw,linePsi_rawMap,Scheme.Hom.comp_rawMap]
    rfl
  obtain ⟨hv,hv'⟩ := ray_order f hf hd hp hc (pencil_singleton hc h) h l m hl hm
    hdiff (u.reg _ _) he z hz
  rw [← heq] at hv hv'
  exact ray_reflection ψ s hv'
    (ray_simple hc h hfix u hne l hz hv') d hv

theorem full_of_pencil (hf : f ≫ base K = base K) (hd : 0 < d)
    (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d)) :
    localIdeal f p 1 ≤ maximalIdeal ((space K).Os p)^d := by
  obtain ⟨u⟩ := PencilFrame.exists_frame hc
  have he := pencil_fixes_vertex f p hc h
  have h₁ := pencil_form_order hc h he hf hd hp u (Or.inl one_ne_zero : (1:K) ≠ 0 ∨ (0:K) ≠ 0)
  have h₂ := pencil_form_order hc h he hf hd hp u (Or.inr one_ne_zero : (0:K) ≠ 0 ∨ (1:K) ≠ 0)
  rw [u.at_vertex,map_one,map_zero,zero_mul,add_zero,one_mul] at h₁
  rw [u.at_vertex,map_one,map_zero,zero_mul,zero_add,one_mul] at h₂
  rw [← iterate_germ_mem_iff f p he 1 d]
  intro t ht
  rw [u.gen] at ht
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp ht
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hb
  rw [Function.iterate_one,← e,map_add,map_mul,map_mul]
  exact add_mem (Ideal.mul_mem_right _ _ h₁) (Ideal.mul_mem_right _ _ h₂)

end DML.ProjectivePlane
