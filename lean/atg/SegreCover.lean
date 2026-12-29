module
public import SegreForms
public import ConicTransport

@[expose] public noncomputable section
namespace DML.Segre
open DML.ProjectivePlane MvPolynomial

private theorem hom_eval_scale {K : Type} [Field K] {σ : Type} [Fintype σ]
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d)
    (v : σ → K) (t : K) : eval (t • v) p = t^d * eval v p := by
  exact AlgebraicGeometry.PSpace.hom_eval_scale hp (eval (t • v)) (eval v) t
    (by simp) (by simp [Pi.smul_apply])

private theorem ev_subst {K : Type} [Field K] (x y : V2 K)
    (S : Fin 3 → Quad K) (p : Form K) :
    ev x y (aeval S p) = eval (fun i => ev x y (S i)) p := by
  have he : (ev x y).comp (aeval S : Form K →ₐ[K] Quad K).toRingHom =
      eval (fun i => ev x y (S i)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ev]
    · intro i; simp
  exact DFunLike.congr_fun he p

private theorem bi_subst {K : Type} [Field K] {p : Form K} {d : ℕ}
    (hp : p.IsHomogeneous d) (S : Fin 3 → Quad K) (hs : ∀ i, Bi (S i) 1 1) :
    Bi (aeval S p) d d := by
  intro x y t s
  rw [ev_subst, ev_subst]
  have he : (fun i => ev (t • x) (s • y) (S i)) =
      (t*s) • (fun i => ev x y (S i)) := by
    funext i
    simpa [Bi, pow_one, Pi.smul_apply, smul_eq_mul] using hs i x y t s
  rw [he, hom_eval_scale hp, mul_pow]

private def segSig {K : Type} [Field K] : Fin 3 → Quad K :=
  ![2 * X (Sum.inl 0) * X (Sum.inr 0),
    X (Sum.inl 0) * X (Sum.inr 1) + X (Sum.inl 1) * X (Sum.inr 0),
    2 * X (Sum.inl 1) * X (Sum.inr 1)]

private def segDel {K : Type} [Field K] : Quad K :=
  X (Sum.inl 0) * X (Sum.inr 1) - X (Sum.inl 1) * X (Sum.inr 0)

private def sigVal {K : Type} [Field K] (x y : V2 K) : Triple K :=
  ![2*x 0*y 0, x 0*y 1+x 1*y 0, 2*x 1*y 1]

private def delVal {K : Type} [Field K] (x y : V2 K) : K := x 0*y 1-x 1*y 0

private theorem sig_eval {K : Type} [Field K] (x y : V2 K) (i : Fin 3) :
    ev x y (segSig i) = sigVal x y i := by
  fin_cases i <;> simp [segSig, sigVal, ev]

private theorem del_eval {K : Type} [Field K] (x y : V2 K) :
    ev x y segDel = delVal x y := by simp [segDel, delVal, ev]

private theorem sig_bi {K : Type} [Field K] (i : Fin 3) : Bi (segSig (K := K) i) 1 1 := by
  intro x y t s
  fin_cases i <;> simp [sig_eval, sigVal, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem del_bi {K : Type} [Field K] : Bi (segDel (K := K)) 1 1 := by
  intro x y t s
  simp [del_eval, delVal, Pi.smul_apply, smul_eq_mul]
  ring

private theorem sig_quad {K : Type} [Field K] (x y : V2 K) :
    sigVal x y 0 * sigVal x y 2 - (sigVal x y 1)^2 = -(delVal x y)^2 := by
  simp [sigVal, delVal]
  ring

private theorem sig_ne {K : Type} [Field K] [CharZero K]
    {x y : V2 K} (hx : x ≠ 0) (hy : y ≠ 0) : sigVal x y ≠ 0 := by
  intro hh
  have h0 := congrFun hh 0
  have h1 := congrFun hh 1
  have h2 := congrFun hh 2
  simp [sigVal] at h0 h1 h2
  have xzero (h0 : x 0 = 0) (h1 : x 1 = 0) : x = 0 := by
    funext i
    fin_cases i <;> assumption
  have yzero (h0 : y 0 = 0) (h1 : y 1 = 0) : y = 0 := by
    funext i
    fin_cases i <;> assumption
  by_cases h : x 0 = 0
  · have hx1 : x 1 ≠ 0 := fun hh => hx (xzero h hh)
    have hy1 : y 1 = 0 := h2.resolve_left hx1
    have hy0 : y 0 = 0 := (mul_eq_zero.mp (by simpa [h] using h1)).resolve_left hx1
    exact hy (yzero hy0 hy1)
  · have hy0 : y 0 = 0 := h0.resolve_left h
    have hy1 : y 1 = 0 := (mul_eq_zero.mp (by simpa [hy0] using h1)).resolve_left h
    exact hy (yzero hy0 hy1)

theorem conic_cover {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {P : Form K} (hp : P.IsHomogeneous 2) (h : Prime P) {d : ℕ}
    (F : Fin 3 → Form K) (hh : ∀ i, (F i).IsHomogeneous d)
    (hb : ∀ v : Triple K, v ≠ 0 → (fun i => eval v (F i)) ≠ 0)
    {c : K} (hc : c ≠ 0) (he : aeval F P = C c * P^d) :
    ∃ A B C D : Quad K, Bi A d d ∧ Bi B d d ∧ Bi C d d ∧ Bi D d d ∧
      A*D=B*C ∧
      (∀ x y : V2 K, x ≠ 0 → y ≠ 0 → ev x y A ≠ 0 ∨ ev x y B ≠ 0 ∨
        ev x y C ≠ 0 ∨ ev x y D ≠ 0) ∧
      ∀ x y : V2 K, ev x y B - ev x y C = (x 0*y 1-x 1*y 0)^d := by
  classical
  obtain ⟨G,hG,hbG,heG⟩ := conic_transport hp h F hh hb he
  obtain ⟨k,hk⟩ := IsAlgClosed.exists_pow_nat_eq (-c * (-1 : K)^d) (by decide : 0 < 2)
  have hk0 : k ≠ 0 := by
    intro hk0
    rw [hk0,zero_pow (by decide : 2 ≠ 0)] at hk
    exact (mul_ne_zero (neg_ne_zero.mpr hc) (pow_ne_zero _ (by norm_num))) hk.symm
  let T : Fin 3 → Quad K := fun i => aeval (segSig (K := K)) (G i)
  let H := (segDel (K := K))^d
  have hT (i : Fin 3) : Bi (T i) d d := bi_subst (hG i) segSig sig_bi
  have hH : Bi H d d := by simpa [H] using (del_bi (K := K)).pow d
  have tval (x y : V2 K) (i : Fin 3) : ev x y (T i) = eval (sigVal x y) (G i) := by
    dsimp only [T]
    rw [ev_subst]
    simp only [sig_eval]
  have hval (x y : V2 K) : ev x y H = (delVal x y)^d := by
    simp [H, del_eval]
  have ht (x y : V2 K) : ev x y (T 0) * ev x y (T 2) =
      (ev x y (T 1))^2 - k^2 * (ev x y H)^2 := by
    have hq := heG (sigVal x y)
    rw [sig_quad] at hq
    have hpw : (-(delVal x y)^2)^d = (-1 : K)^d * ((delVal x y)^d)^2 := by
      rw [neg_pow]
      simp only [← pow_mul]
      congr 1
      rw [Nat.mul_comm]
    rw [hpw] at hq
    rw [tval, tval, tval, hval, hk]
    linear_combination hq
  let a : K := (2*k)⁻¹
  let A := C a * T 0
  let B := C a * (T 1 + C k * H)
  let E := C a * (T 1 - C k * H)
  let D := C a * T 2
  have ha : a * (2*k) = 1 := inv_mul_cancel₀ (mul_ne_zero (by norm_num) hk0)
  have hck : Bi (C k * H) d d := hH.smul k
  refine ⟨A,B,E,D,(hT 0).smul a,((hT 1).add hck).smul a,
    ((hT 1).sub hck).smul a,(hT 2).smul a,?_,?_,?_⟩
  · apply ev_ext
    intro x y
    simp only [A,B,E,D,map_mul,map_add,map_sub,ev,eval_C]
    change a * ev x y (T 0) * (a * ev x y (T 2)) =
      a * (ev x y (T 1) + k * ev x y H) * (a * (ev x y (T 1) - k * ev x y H))
    linear_combination a^2 * ht x y
  · intro x y hx hy
    by_contra! hz
    obtain ⟨h0,h1,h2,h3⟩ := hz
    have ha0 : a ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) hk0)
    have g0 : ev x y (T 0) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left ha0
      simpa [A,ev] using h0
    have g2 : ev x y (T 2) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left ha0
      simpa [D,ev] using h3
    have g1 : ev x y (T 1) = 0 := by
      have h1' : ev x y (T 1) + k * ev x y H = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left ha0
        simpa [B,ev] using h1
      have h2' : ev x y (T 1) - k * ev x y H = 0 := by
        apply (mul_eq_zero.mp ?_).resolve_left ha0
        simpa [E,ev] using h2
      linear_combination (1/2 : K) * h1' + (1/2 : K) * h2'
    apply hbG (sigVal x y) (sig_ne hx hy)
    funext i
    fin_cases i
    · simpa [tval] using g0
    · simpa [tval] using g1
    · simpa [tval] using g2
  · intro x y
    simp only [B,E,map_mul,map_add,map_sub,ev,eval_C]
    change a * (ev x y (T 1) + k * ev x y H) -
      a * (ev x y (T 1) - k * ev x y H) = (delVal x y)^d
    rw [hval]
    linear_combination (delVal x y)^d * ha

end DML.Segre
