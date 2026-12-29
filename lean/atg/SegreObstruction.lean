module

public import SegreDiagonal
public import SegreFactors
public import SegreResultant
public import ConicRank

/-! A base-free rank-one matrix on the product splits into the two
rulings. Its alternating part cannot be a higher diagonal power. -/
@[expose] public noncomputable section
namespace DML.Segre
open MvPolynomial

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

theorem no_cover {d : ℕ} (hd : 1 < d) (A B C D : Quad K)
    (hA : Bi A d d) (hB : Bi B d d) (hC : Bi C d d) (hD : Bi D d d)
    (he : A*D = B*C)
    (hn : ∀ x y : V2 K, x ≠ 0 → y ≠ 0 →
      ev x y A ≠ 0 ∨ ev x y B ≠ 0 ∨ ev x y C ≠ 0 ∨ ev x y D ≠ 0)
    (h : ∀ x y : V2 K, ev x y B - ev x y C = (x 0*y 1-x 1*y 0)^d) : False := by
  obtain ⟨a,b,c,e,rfl,rfl,rfl,rfl,ha,hb,hc,he',hf,hg⟩ :=
    factor_cover (by omega : 0 < d) A B C D hA hD he hn h
  obtain ⟨m,n,hm,hn',ba,bb,bc,be⟩ := matching_degrees ha hb hc he' hA hB hC hD
  have hmn := biform_split ba bb hf
  have hmn' := biform_split bc be hg
  rcases (show (m = d ∧ n = 0) ∨ (m = 0 ∧ n = d) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [Nat.sub_self,Nat.sub_zero] at bc be
    apply DML.ProjectivePlane.conic_rank hd (fun x => ev x 0 a) (fun x => ev x 0 b)
      (fun y => ev 0 y e) (fun y => ev 0 y c)
    intro x y _ _
    simpa only [map_mul,ba.first_only x y,bb.first_only x y,bc.second_only x y,
      be.second_only x y] using h x y
  · rw [Nat.sub_self,Nat.sub_zero] at bc be
    apply DML.ProjectivePlane.conic_rank hd (fun x => ev x 0 e) (fun x => ev x 0 c)
      (fun y => ev 0 y a) (fun y => ev 0 y b)
    intro x y _ _
    simpa only [map_mul,ba.second_only x y,bb.second_only x y,bc.first_only x y,
      be.first_only x y,mul_comm] using h x y

end DML.Segre
