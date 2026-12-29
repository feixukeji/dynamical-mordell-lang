module

public import ReturningIntersection

/-! Depth is one plus the local order. It is submultiplicative under
flat pullback, with local degree as the factor. -/
@[expose] public noncomputable section
namespace DML.Ramification
open AlgebraicGeometry CategoryTheory Set Function IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped ENat

variable {X : Scheme.{0}} (f : X ⟶ X)

def depth (x z : X) (k : ℕ) : ℕ :=
  sInf {n : ℕ | (morphismIterate f k).rawMap (primeEquation x) z ∉ maximalIdeal (X.Os z)^n}

theorem below_depth {x z : X} {k m : ℕ} (hm : m < depth f x z k) :
    (morphismIterate f k).rawMap (primeEquation x) z ∈ maximalIdeal (X.Os z)^m :=
  not_not.mp (Nat.notMem_of_lt_sInf (s := {n : ℕ | (morphismIterate f k).rawMap
    (primeEquation x) z ∉ maximalIdeal (X.Os z)^n}) hm)

theorem image_closed [IsFinite f] {z : X} (hz : IsClosed {z}) : IsClosed {f z} := by
  simpa using f.isClosedMap _ hz

theorem iterate_first (k : ℕ) :
    morphismIterate f (k+1) = f ≫ morphismIterate f k := by
  have h := iterate_left f k 1
  rw [show morphismIterate f 1 = f by simp [morphismIterate]] at h
  exact h

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [AlgebraicGeometry.IsIntegral X] {π : X ⟶ Sp K} [IsProjective π]
    (h : SmoothN π 2) [IsFinite f] [Flat f] [IsDominant f] {x : X}
    (hx : Order.height x = 1)

include h hx

omit [IsFinite f] [Flat f] [IsDominant f] [IsAlgClosed K] in
theorem depth_initial : ∃ N, ∀ z : X, depth f x z 0 ≤ N := by
  obtain ⟨N,hN⟩ := prime_order_bound h hx
  refine ⟨N,fun z => Nat.sInf_le ?_⟩
  simp only [mem_ofPred_eq,morphismIterate,Scheme.Hom.id_rawMap,RingHom.id_apply]
  exact hN z

theorem depth_spec (z : X) (hz : IsClosed {z}) (k : ℕ) :
    (morphismIterate f k).rawMap (primeEquation x) z ∉
      maximalIdeal (X.Os z) ^ depth f x z k := by
  have := h.smooth
  induction k generalizing z with
  | zero =>
    obtain ⟨N,hN⟩ := prime_order_bound h hx
    apply Nat.sInf_mem (s := {n : ℕ | (morphismIterate f 0).rawMap
      (primeEquation x) z ∉ maximalIdeal (X.Os z)^n})
    exact ⟨N,by simpa only [mem_ofPred_eq,morphismIterate,Scheme.Hom.id_rawMap,
      RingHom.id_apply] using hN z⟩
  | succ k ih =>
    have := π.isRegularLocalRing z
    have hc := image_closed f hz
    have he := (length_degree π f z hc).1
    apply Nat.sInf_mem (s := {n : ℕ | (morphismIterate f (k+1)).rawMap
      (primeEquation x) z ∉ maximalIdeal (X.Os z)^n})
    refine ⟨coverDegree f * depth f x (f z) k,?_⟩
    simp only [mem_ofPred_eq,iterate_first f k,Scheme.Hom.comp_rawMap,
      RingHom.comp_apply,Scheme.Hom.rawMap_apply f]
    exact order_under_flat (f.mapOs z) (Flat.stalkMap f z) he (ih _ hc)

theorem depth_step {z : X} (hz : IsClosed {z}) (k : ℕ) {N : ℕ}
    (hn : localLength f z ≤ N) :
    depth f x z (k+1) ≤ N * depth f x (f z) k := by
  have := h.smooth
  have := π.isRegularLocalRing z
  apply Nat.sInf_le
  simp only [mem_ofPred_eq,iterate_first f k,Scheme.Hom.comp_rawMap,
    RingHom.comp_apply,Scheme.Hom.rawMap_apply f]
  exact order_under_flat (f.mapOs z) (Flat.stalkMap f z) hn
    (depth_spec f h hx _ (image_closed f hz) k)

theorem depth_coarse {z : X} (hz : IsClosed {z}) (k : ℕ) :
    depth f x z (k+1) ≤ coverDegree f * depth f x (f z) k :=
  depth_step f h hx hz k (length_degree π f _ (image_closed f hz)).1

theorem bounded_by_depth {k N : ℕ} (hb : ∀ z : X, IsClosed {z} → depth f x z k ≤ N) :
    MultiplicityBound x f k N := fun z hz hv =>
  depth_spec f h hx z hz k (Ideal.pow_le_pow_right ((hb z hz).trans (Nat.le_succ _)) hv)

end DML.Ramification
