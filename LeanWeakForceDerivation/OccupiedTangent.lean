import LeanWeakForceDerivation.OccupiedPolarization
import C19Core.Step

/-! Exact live-regulator response to an occupied matter tangent of the
unchanged native action. The calculation does not introduce a spinor or
freeze χ during the subsequent native update. -/

namespace LeanWeakForce

open LeanDirac

noncomputable section

def uniformRadialChiDirection {Site : Type} : State Site where
  psi := fun _ => c3Zero
  chi := fun _ => axialChi 1

theorem uniform_chi_test_area_zero {Site : Type}
    (psi chi : C3) (edge : Bond Site) :
    exteriorAreaBondFirstVariation chi0
      (constantNativeState psi chi) uniformRadialChiDirection edge = 0 := by
  simp [exteriorAreaBondFirstVariation, bondAreaDifference,
    constantNativeState, difference, c3RealPair]

theorem uniform_chi_test_spring_zero {Site : Type}
    (psi chi : C3) (edge : Bond Site) :
    substrateChiSpringBondFirstVariation
      (constantNativeState psi chi) uniformRadialChiDirection edge = 0 := by
  simp [substrateChiSpringBondFirstVariation, chiBondDifference,
    constantNativeState, difference, c3RealPair]

theorem uniform_chi_test_first_variation {Site Edge : Type}
    [Fintype Site] [Fintype Edge]
    (psi chi : C3) (bond : Edge → Bond Site) :
    substratePotentialFirstVariation chi0
      (constantNativeState psi chi) uniformRadialChiDirection bond =
      ∑ site : Site,
        substrateSitePotentialFirstVariation chi0
          (constantNativeState psi chi) uniformRadialChiDirection site := by
  simp [substratePotentialFirstVariation, uniform_chi_test_area_zero,
    uniform_chi_test_spring_zero]

/-- The complete action's χ source changes when Ψ changes on an occupied
uniform state. Both native fields remain in the variational equations; the
area and spring pieces vanish here only because every site is identical. -/
theorem occupied_uniform_chi_source_increment
    {Site Edge : Type} [Fintype Site] [Fintype Edge]
    (bond : Edge → Bond Site) (p r eps : ℝ) :
    substratePotentialFirstVariation chi0
        (constantNativeState (firstPolarization p eps) (axialChi r))
        uniformRadialChiDirection bond -
      substratePotentialFirstVariation chi0
        (constantNativeState (occupiedPsi p) (axialChi r))
        uniformRadialChiDirection bond =
      (Fintype.card Site : ℝ) * r * (2 * p * eps + eps ^ 2) := by
  rw [uniform_chi_test_first_variation,
    uniform_chi_test_first_variation]
  simp [substrateSitePotentialFirstVariation,
    substrateRadialWellFirstVariation, constantNativeState,
    uniformRadialChiDirection, firstPolarization, occupiedPsi,
    axialChi, density, c3RealPair, c3Zero,
    Fin.sum_univ_succ, Complex.normSq]
  ring

/-- The mixed occupied matter-to-regulator tangent coefficient, derived as
the real derivative of the full native potential's χ variation. At zero Ψ
the coefficient vanishes; at nonzero Ψ and χ it is nonzero. -/
theorem occupied_uniform_chi_mixed_tangent
    {Site Edge : Type} [Fintype Site] [Fintype Edge]
    (bond : Edge → Bond Site) (p r : ℝ) :
    AnalyticHasDerivAt
      (fun eps : ℝ => substratePotentialFirstVariation chi0
        (constantNativeState (firstPolarization p eps) (axialChi r))
        uniformRadialChiDirection bond)
      ((Fintype.card Site : ℝ) * 2 * p * r) 0 := by
  have hfun :
      (fun eps : ℝ => substratePotentialFirstVariation chi0
        (constantNativeState (firstPolarization p eps) (axialChi r))
        uniformRadialChiDirection bond) =
      (fun eps : ℝ =>
        substratePotentialFirstVariation chi0
          (constantNativeState (occupiedPsi p) (axialChi r))
          uniformRadialChiDirection bond +
        (Fintype.card Site : ℝ) * r * (2 * p * eps + eps ^ 2)) := by
    funext eps
    have h := occupied_uniform_chi_source_increment bond p r eps
    linarith
  rw [hfun]
  convert (hasDerivAt_const (𝕜 := ℝ) 0
    (substratePotentialFirstVariation chi0
      (constantNativeState (occupiedPsi p) (axialChi r))
      uniformRadialChiDirection bond)).add
    ((HasDerivAt.const_mul ((Fintype.card Site : ℝ) * r)
      ((HasDerivAt.const_mul (2 * p) (hasDerivAt_id (0 : ℝ))).add
        (hasDerivAt_pow 2 (0 : ℝ))))) using 1
  · funext eps
    simp only [Pi.add_apply, id_eq]
  · norm_num
    ring

theorem occupied_uniform_chi_mixed_tangent_ne_zero
    {Site Edge : Type} [Fintype Site] [Nonempty Site] [Fintype Edge]
    (_bond : Edge → Bond Site) (p r : ℝ)
    (hp : p ≠ 0) (hr : r ≠ 0) :
    (Fintype.card Site : ℝ) * 2 * p * r ≠ 0 := by
  have hcard : (Fintype.card Site : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt Fintype.card_pos)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hcard (by norm_num)) hp) hr

end
end LeanWeakForce
