module

public import DvrBound

@[expose] public noncomputable section
namespace DML.Ramification

theorem ray_sum_weak {n d B S : ℕ} (hn : n ≤ d) (f : Fin n → ℕ)
    (hb : ∀ i, f i ≤ S + B) : (∑ i, f i) ≤ d*S + d*B := by
  calc
    _ ≤ ∑ _i : Fin n, (S+B) := Finset.sum_le_sum (fun i _ => hb i)
    _ = n * (S+B) := by simp
    _ ≤ d * (S+B) := Nat.mul_le_mul_right _ hn
    _ = _ := by ring

theorem ray_sum {n d B S : ℕ} (hd : 0 < d) (hn : n ≤ d) (f : Fin n → ℕ)
    (hb : ∀ i, f i ≤ S + B) (h : n = d → ∃ i, f i ≤ S) :
    (∑ i, f i) ≤ d*S + (d-1)*B := by
  classical
  by_cases he : n = d
  · subst n
    obtain ⟨j,hj⟩ := h rfl
    have hh : (∑ i ∈ (Finset.univ : Finset (Fin d)).erase j, f i) ≤ (d-1)*(S+B) := by
      calc
        _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin d)).erase j, (S+B) :=
          Finset.sum_le_sum (fun i _ => hb i)
        _ = _ := by simp
    have heq := Finset.sum_erase_add (Finset.univ : Finset (Fin d)) f (Finset.mem_univ j)
    have heqd : d-1+1 = d := by omega
    nlinarith
  · have hn' : n ≤ d-1 := by omega
    calc
      _ ≤ ∑ _i : Fin n, (S+B) := Finset.sum_le_sum (fun i _ => hb i)
      _ = n * (S+B) := by simp
      _ ≤ d*S + (d-1)*B := by
        have h1 := Nat.mul_le_mul_right S hn
        have h2 := Nat.mul_le_mul_right B hn'
        nlinarith

end DML.Ramification
