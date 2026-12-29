module

public import PrimeGerm
public import RadialPreimage
public import TangentLine

@[expose] public noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing Order
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry DML.Ramification

set_option backward.isDefEq.respectTransparency false in
theorem radial_comap_ne_bot {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {p : space K} {f : space K ⟶ space K} {d : ℕ} [IsFinite f] [IsDominant f]
    (hc : IsClosed {p}) (h : Pencil f p d) {q : space K} (hq : Order.height q = 1)
    (hpq : p ∈ closure {q}) (hfix : f p = p) :
    (P q p hpq).comap (DML.Ramification.germ f p hfix) ≠ ⊥ := by
  have := integral K
  have : LocallyOfFiniteType (base K) := inferInstance
  have : Smooth (base K) := inferInstanceAs (Smooth (prod.fst : space K ⟶ Sp K))
  have hs := rank_two (base K) (surface K)
  have hq' : Order.height (f q) = 1 := (height_image (base K) f q).trans hq
  have hpq' : p ∈ closure {f q} := (radial_prime_image hc h hq hpq).2
  have hreg : (primeLine (f q)).Reg (primeEquation (f q)) :=
    (cuts_cartier (prime_cartier hs (f q) hq')).reg
  have hmem : primeEquation (f q) p ∈ (P q p hpq).comap (germ f p hfix) := by
    rw [Ideal.mem_comap, germ_on_raw]
    apply (section_mem_P hpq (hreg.pull f)).mpr
    exact fun hu => ((prime_equation_unit hs hq' (f q)).mp
      ((f.isUnit_rawMap _ q).mp hu)) (subset_closure rfl)
  intro he
  have hz : primeEquation (f q) p = 0 := by
    rw [he] at hmem
    exact hmem
  exact prime_equation_ne hs hq' p hz

end DML.ProjectivePlane
