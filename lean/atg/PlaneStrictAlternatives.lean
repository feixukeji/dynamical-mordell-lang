import DegreeMultiplicity
import ReturningLineDML
import PlaneMarkedAlternatives

/-! The two remaining branches both have a fixed singleton fibre
of maximal attraction with a strict loss on every iterate. In the
line case this holds at every centre, with uniform control of the
multiplicities already at layer zero. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory Set IsLocalRing MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] integral
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
open Filter Function

theorem plane_strict_alternatives {k : Type} [Field k] [CharZero k]
    (u : space k ⟶ space k) (hu : u ≫ base k = base k)
    (bad : ¬ FieldDML (base k) u hu) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : (⊤ : IntermediateField ℚ E).FG),
      let F := AlgebraicClosure E
      ∃ (g : space F ⟶ space F) (d : ℕ), g ≫ base F = base F ∧
        IsFinite g ∧ ∃ _ : IsDominant g, 1 < d ∧
        (g.lineMap (hyperplane F)).Isomorphic (hyperplane F ^ d) ∧
        GrowingChain g ∧ ¬ SchemeDML g ∧
        (∃ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x)) ∧
        (∃ p : space F, IsClosed {p} ∧ g p = p ∧ (⇑g) ⁻¹' {p} = {p} ∧
          MaximalAttraction g p d ∧ ∀ n : ℕ, 0 < n →
            (¬ localIdeal g p n ≤ maximalIdeal ((space F).Os p)^(d^n)) ∧
            ¬ Pencil (morphismIterate g n) p (d^n)) ∧
        ((∃ l : Line F, (⇑g) ⁻¹' l.carrier = l.carrier ∧ AffineChain F d ∧
          ∃ w : MarkedWitness g l d,
          (∀ i : ℕ, (w.c.deg (hyperplane F) i).toNat ≤ d *
            ∑ z ∈ (w.low i).1.toFinset, (localLength (w.c.ν i) z).toNat) ∧
          ∀ p ∈ w.c.centres l.carrier 0, StrictReturns g p d ∧
            ∀ m : Line F, p ∈ m.carrier → ∀ b : ℕ, 0 < b →
              (⇑(morphismIterate g b)) ⁻¹' m.carrier = m.carrier → l.carrier = m.carrier) ∨
         (NoInvariantLines g ∧ ¬ InvariantCurve g ∧ 3 ≤ d ∧
          ∀ x ∈ primes g, Function.Injective (fun n : ℕ => (⇑g)^[n] x) →
          ∃ z ∈ closure {x}, IsClosed {z} ∧ g z = z ∧ (⇑g) ⁻¹' {z} = {z} ∧
            MaximalAttraction g z d ∧ localIdeal g z 2 ≤ maximalIdeal ((space F).Os z)^2 ∧
            ∀ n : ℕ, 0 < n →
              letI := iterate_dominant g n
              (¬ localIdeal g z n ≤ maximalIdeal ((space F).Os z)^(d^n)) ∧
              IsEmpty (Parameter (morphismIterate g n)) ∧
              ∀ v : Axes F, v.Centered z → ¬ FiniteChartTest (morphismIterate g n) v (d^n))) := by
  obtain ⟨E,_,_,fg,g,d,hg,hfin,hdom,hd,hp,chain,hb,hw,alt⟩ :=
    plane_marked_alternatives u hu bad
  refine ⟨E,inferInstance,inferInstance,fg,g,d,hg,hfin,hdom,hd,hp,chain,hb,hw,?_⟩
  rcases alt with ⟨l,hl,⟨w⟩,ha⟩|h
  · obtain ⟨p,hz⟩ := w.nonempty
    obtain ⟨hc,hfix,_,hs,hm,_⟩ := w.maximal _ hz
    have hst : StrictReturns g p d := fun n hn _ => w.strict hg hd hp l hl hz n hn
    refine ⟨⟨p,hc,hfix,hs,hm,fun n hn => ⟨w.strict hg hd hp l hl hz n hn,
      hst.no_pencil hg hd hp hc hn⟩⟩,Or.inl ⟨l,hl,ha,w,w.degree_bound hg hd hp l hl,?_⟩⟩
    intro q hq
    have hst' : StrictReturns g q d := fun n hn _ => w.strict hg hd hp l hl hq n hn
    have hq' : q ∈ l.carrier := by obtain ⟨z,hz',rfl⟩ := hq; exact hz'
    obtain ⟨hc',hfix',_,hs',_⟩ := w.maximal _ hq
    have hm' : q ∈ maximalCycles g d := (exceptional_on_line hg hd hp l hl hq').mp
      ⟨hc',1,Nat.one_pos,hfix',fun _ h => hs'.le h⟩
    exact ⟨hst',fun m hmq _ hpos hmb => hst'.unique_line hg hd hp hm' l m hq' hmq
      Nat.one_pos hpos (by simpa [morphismIterate] using hl) hmb⟩
  refine ⟨?_,Or.inr h⟩
  obtain ⟨x,hx,hi⟩ := hw
  obtain ⟨z,_,hc,hfix,hs,hm,_,hr⟩ := h.2.2.2 x hx hi
  have hst : StrictReturns g z d := fun n hn _ => (hr n hn).1
  exact ⟨z,hc,hfix,hs,hm,fun n hn => ⟨(hr n hn).1,hst.no_pencil hg hd hp hc hn⟩⟩

end DML.ProjectivePlane
