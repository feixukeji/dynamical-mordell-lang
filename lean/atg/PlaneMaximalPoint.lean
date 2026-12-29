import PlaneAttraction
import MaximalTangent

/-! The fixed exceptional point in a plane obstruction can be required to
have full asymptotic attraction. Its second differential iterate vanishes. -/
noncomputable section
namespace DML.ProjectivePlane
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set IsLocalRing Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open DML.Ramification DML.Extension

variable {K : Type} [Field K] [CharZero K]
    (f : space K ⟶ space K) (hf : f ≫ base K = base K)

theorem fixed_rate_obstruction (bad : ¬ FieldDML (base K) f hf)
    {d : ℕ} (hd : 1 < d) (hp : (f.lineMap (hyperplane K)).Isomorphic (hyperplane K ^ d))
    (hfix : ∀ z ∈ exceptionalPoints (geometricMap f hf),
      (⇑(geometricMap f hf)) ⁻¹' {z} = {z}) :
    let G := geometricMap f hf
    ∀ x ∈ primes G, Function.Injective (fun k : ℕ => (⇑G)^[k] x) →
      ∃ z ∈ closure {x}, IsClosed {z} ∧ G z = z ∧ (⇑G) ⁻¹' {z} = {z} ∧
        MaximalAttraction G z d ∧ localIdeal G z 2 ≤ maximalIdeal ((geom (base K)).Os z)^2 := by
  intro G x hx hi
  obtain ⟨z,hzx,hz⟩ := rate_obstruction f hf hd hp bad x hx hi
  have hze := maximal_subset G d hz
  have hs := hfix z hze
  have hgz : G z = z := hs.ge (mem_singleton _)
  have := geometric K
  let j := geomProj (base K)
  let q := geomπ (base K)
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have sq : IsPullback j q (base K) (geomBase K) := .of_hasPullback ..
  have : IsProjective q := IsProjective.of_isPullback sq inferInstance
  have : IsAffineHom j := MorphismProperty.of_isPullback sq.flip
    (inferInstance : IsAffineHom (geomBase K))
  have dim := (Extension.dimension (base K) (geomBase K) j q sq).trans (surface K)
  have hg : G ≫ q = q := Extension.over (base K) f hf _
  have ha := (ample K).pull_affine j
  have hp' := pull_polarization j (Extension.square (base K) f hf (geomBase K)).w.symm hp
  obtain ⟨_,_,_⟩ := wandering_map_data q dim G hg ha hd hp' hi
  have hr := polarized_rank q dim G hg ha hd hp'
  exact ⟨z,hzx,hze.1,hgz,hs,fixed_maximal q dim G hze.1 hgz hd hr hz hg⟩

theorem maximal_point_failure (bad : ¬ FieldDML (base K) f hf) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : (⊤ : IntermediateField ℚ E).FG)
      (g : space E ⟶ space E) (hg : g ≫ base E = base E) (d : ℕ),
      let G := geometricMap g hg
      ¬ SchemeDML g ∧ 1 < d ∧ (g.lineMap (hyperplane E)).Isomorphic (hyperplane E ^ d) ∧
      (exceptionalPoints G).Finite ∧
      (∀ z ∈ exceptionalPoints G, (⇑G) ⁻¹' {z} = {z}) ∧
      (∃ x ∈ primes G, Function.Injective (fun n : ℕ => (⇑G)^[n] x)) ∧
      ∀ x ∈ primes G, Function.Injective (fun n : ℕ => (⇑G)^[n] x) →
        ∃ z ∈ closure {x}, IsClosed {z} ∧ G z = z ∧ (⇑G) ⁻¹' {z} = {z} ∧
          Tendsto (fun k : ℕ => (attract G z k : ℝ)^((k : ℝ)⁻¹)) atTop (𝓝 (d:ℝ)) ∧
          localIdeal G z 2 ≤ maximalIdeal ((geom (base E)).Os z)^2 := by
  obtain ⟨E,_,_,fg,g,hg,hbad,hfix⟩ := fixed_ground_failure f hf bad
  have hb : ¬ FieldDML (base E) g hg := fun h => hbad (FieldDML.to_scheme _ _ _ h)
  obtain ⟨_,_,d,hd,hp⟩ := failure_expands g hg hb
  obtain ⟨_,hfin,_,hw,_⟩ := necessary_branch g hg hb
  exact ⟨E,inferInstance,inferInstance,fg,g,hg,d,hbad,hd,hp,hfin,hfix,hw,
    fixed_rate_obstruction g hg hb hd hp hfix⟩

end DML.ProjectivePlane
