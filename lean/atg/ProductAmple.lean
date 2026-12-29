import ProductMapSplit
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

noncomputable section
namespace DML.Product
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta.Geometry

set_option backward.isDefEq.respectTransparency false in
theorem product_ample {K : Type} [Field K] {A B : Scheme.{0}}
    (π : A ⟶ Sp K) [IsProjective π] (ρ : B ⟶ Sp K) [IsProjective ρ]
    {L : A.Line} {M : B.Line} (hL : L.IsAmple) (hM : M.IsAmple) :
    ((pullback.fst π ρ).lineMap L * (pullback.snd π ρ).lineMap M).IsAmple := by
  have := IsProjective.isProper π
  have := IsProjective.isProper ρ
  obtain ⟨a,ha,hA⟩ := hL.exists_isVeryAmple π
  obtain ⟨b,hb,hB⟩ := hM.exists_isVeryAmple ρ
  have hvA : (L^(a*b)).IsVeryAmple π := by rw [pow_mul]; exact hA.pow hb
  have hvB : (M^(a*b)).IsVeryAmple ρ := by rw [Nat.mul_comm,pow_mul]; exact hB.pow ha
  have sq : IsPullback (pullback.fst π ρ) (pullback.snd π ρ) π ρ := .of_hasPullback ..
  have : IsProjective (pullback.snd π ρ) := IsProjective.of_isPullback sq inferInstance
  have := IsProjective.isProper (pullback.snd π ρ)
  have := QuasiCompact.compactSpace_of_compactSpace ρ
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd π ρ)
  have hv := (hvA.baseChange sq).comp hvB
  apply (isAmple_pow_iff (Nat.mul_pos ha hb)).mp
  rw [mul_pow,← map_pow,← map_pow]
  exact hv.isAmple

end DML.Product
