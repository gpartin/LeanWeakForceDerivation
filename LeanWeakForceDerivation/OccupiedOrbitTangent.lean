import LeanWeakForceDerivation.OccupiedMixedTangent
import C19Core.Extensions.CoarseGraining.OperationalOrbit

/-! A native, freely evolving occupied history for testing the mixed tangent.
This history is a control for occupied linearization, not a selected electron
or an interacting chiral state. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

def occupiedUniformHistory (L : ℕ) [NeZero L] (n : ℕ) :
    State (PeriodicCubicSite L) :=
  calibrationHistory (fun _ => 1) 1 0 361 0 (1 / 19) n

theorem occupied_uniform_history_free
    (L : ℕ) [NeZero L] (n : ℕ) :
    LeanGauge.advance (1 / 19)
      (c19Bond (periodicC19Geometry L))
      (occupiedUniformHistory L n)
      (occupiedUniformHistory L (n + 1)) =
      occupiedUniformHistory L (n + 2) := by
  unfold occupiedUniformHistory
  apply calibration_exact (periodicC19Geometry L) (fun _ => 1)
    1 0 361 0 (1 / 19)
  · norm_num
  · norm_num
  · norm_num
  · intro i
    norm_num [Complex.normSq]
  · intro i
    simp [spectralRulerForce]
  · norm_num [centeredPhaseRateSq, clockRate]
  · norm_num [centeredPhaseRateSq, rulerRate, clockRate]
  · norm_num [centeredPhaseRateSq, calibrationChiRate, calibrationWell]

def occupiedClockMatter {Site : Type} : Site → C3 :=
  fun _ => ![0, 1, 0]

def occupiedRadialChi {Site : Type} : Site → C3 :=
  fun _ => ![1, 0, 0]

theorem occupied_uniform_history_zero
    (L : ℕ) [NeZero L] :
    occupiedUniformHistory L 0 =
      constantNativeState (![0, 1, 0] : C3) (![19, 0, 0] : C3) := by
  have hp : (occupiedUniformHistory L 0).psi =
      (constantNativeState (![0, 1, 0] : C3) (![19, 0, 0] : C3)).psi := by
    funext site c
    fin_cases c <;>
      norm_num [occupiedUniformHistory, calibrationHistory,
        calibrationLayer, stateOfLayer, constantNativeState, clockAmplitude,
        clockRate, rulerRate, calibrationChiRate, calibrationWell]
  have hc : (occupiedUniformHistory L 0).chi =
      (constantNativeState (![0, 1, 0] : C3) (![19, 0, 0] : C3)).chi := by
    funext site c
    fin_cases c <;>
      norm_num [occupiedUniformHistory, calibrationHistory,
        calibrationLayer, stateOfLayer, constantNativeState, clockAmplitude,
        clockRate, rulerRate, calibrationChiRate, calibrationWell]
  exact congrArg₂ State.mk hp hc

/-- Exact mixed Ψ-to-χ coefficient on the first layer of the live orbit.
The spatial terms vanish here because that layer and both test directions
are uniform; the full C19 potential is still the one being differentiated. -/
theorem occupied_uniform_orbit_mixed_coefficient
    (L : ℕ) [NeZero L] :
    matterChiMixedHessian (occupiedUniformHistory L 0)
      occupiedClockMatter occupiedRadialChi
      (c19Bond (periodicC19Geometry L)) =
      (Fintype.card (PeriodicCubicSite L) : ℝ) * 38 := by
  rw [occupied_uniform_history_zero]
  simp [matterChiMixedHessian, constantNativeState,
    occupiedClockMatter, occupiedRadialChi,
    matterOnlyDirection, chiOnlyDirection,
    bondAreaFirstVariation, bondAreaDifference,
    bondMixedWedge, mixedWedge, wedgeFirstVariation,
    difference, c3RealPair, Fin.sum_univ_three, wedge]
  norm_num

def secondDiracModePosition : UniformCell2 :=
  fun c => if c = 1 then 1 else 0

theorem second_dirac_zero_mode_is_clock_probe
    (L : ℕ) [NeZero L] :
    (periodicNativeTangentState (periodicC19ZeroMode L)
      secondDiracModePosition).psi = occupiedClockMatter := by
  funext site c
  fin_cases c <;>
    simp [periodicNativeTangentState, periodicModeField,
      periodicC19ZeroMode, secondDiracModePosition, occupiedClockMatter]

/-- On an exact occupied history, the existing Ψ-only free Dirac zero mode
has a nonzero χ-source tangent at its first layer. This is the coupled
equation's required response, not a chiral asymmetry. -/
theorem occupied_orbit_dirac_mode_chi_coefficient
    (L : ℕ) [NeZero L] :
    matterChiMixedHessian (occupiedUniformHistory L 0)
      (periodicNativeTangentState (periodicC19ZeroMode L)
        secondDiracModePosition).psi
      occupiedRadialChi (c19Bond (periodicC19Geometry L)) =
      (Fintype.card (PeriodicCubicSite L) : ℝ) * 38 := by
  rw [second_dirac_zero_mode_is_clock_probe]
  exact occupied_uniform_orbit_mixed_coefficient L

theorem occupied_orbit_dirac_mode_chi_nonzero
    (L : ℕ) [NeZero L] :
    matterChiMixedHessian (occupiedUniformHistory L 0)
      (periodicNativeTangentState (periodicC19ZeroMode L)
        secondDiracModePosition).psi
      occupiedRadialChi (c19Bond (periodicC19Geometry L)) ≠ 0 := by
  rw [occupied_orbit_dirac_mode_chi_coefficient]
  have hcard : (Fintype.card (PeriodicCubicSite L) : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt Fintype.card_pos)
  exact mul_ne_zero hcard (by norm_num)

/-- The reference is occupied at every site on every free layer. -/
theorem occupied_uniform_history_matter_density
    (L : ℕ) [NeZero L] (n : ℕ) (site : PeriodicCubicSite L) :
    density ((occupiedUniformHistory L n).psi site) = 1 := by
  have hnorm : Complex.normSq
      (clockAmplitude 1 (1 / 19) (clockRate 1 0 361) n) = 1 := by
    rw [clock_norm 1 (1 / 19) (clockRate 1 0 361) n
      (by norm_num [centeredPhaseRateSq, clockRate])]
    norm_num [Complex.normSq]
  simpa [occupiedUniformHistory, calibrationHistory, calibrationLayer,
    stateOfLayer, density, Fin.sum_univ_three, clockAmplitude,
    Complex.normSq] using hnorm

theorem occupied_uniform_history_chi_changes
    (L : ℕ) [NeZero L] (site : PeriodicCubicSite L) :
    (occupiedUniformHistory L 1).chi site 0 ≠
      (occupiedUniformHistory L 0).chi site 0 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num [occupiedUniformHistory, calibrationHistory, calibrationLayer,
    stateOfLayer, clockAmplitude, harmonicPhaseStep,
    calibrationChiRate, calibrationWell, clockRate, rulerRate] at hre

def occupiedUniformPerturbation (L : ℕ) [NeZero L] (eps : ℝ) :
    State (PeriodicCubicSite L) :=
  stateOfLayer (calibrationLayer (fun _ => 1) ((1 + eps : ℝ) : ℂ) 0 19)

theorem occupied_uniform_perturbation_chi_force
    (L : ℕ) [NeZero L] (eps : ℝ)
    (site : PeriodicCubicSite L) :
    (vectorForce (periodicC19Geometry L)
      (vectorLayer (occupiedUniformPerturbation L eps)) site).2 0 =
      -((19 * (1 + eps) ^ 2 : ℝ) : ℂ) := by
  have hu : ∀ i : PeriodicCubicSite L,
      Complex.normSq ((fun _ => (1 : ℂ)) i) = 1 := by
    intro i
    norm_num [Complex.normSq]
  have hs : ∀ i : PeriodicCubicSite L,
      spectralRulerForce (periodicC19Geometry L) (fun _ => 1) i =
        -(0 : ℂ) * (fun _ => 1) i := by
    intro i
    simp [spectralRulerForce]
  rw [occupiedUniformPerturbation, vectorLayer_stateOfLayer,
    calibration_vector_force (periodicC19Geometry L) (fun _ => 1) 0
      hu hs ((1 + eps : ℝ) : ℂ) 0 19]
  simp [calibrationLayer, calibrationChiRate, calibrationWell,
    Complex.normSq, Complex.real_smul]
  ring

/-- A Ψ-only change on the current layer changes the *next live χ layer*.
The prior native layer is held identical between the two launches. -/
theorem occupied_orbit_next_chi_kick
    (L : ℕ) [NeZero L] (old : State (PeriodicCubicSite L)) (eps : ℝ)
    (site : PeriodicCubicSite L) :
    (LeanGauge.advance (1 / 19) (c19Bond (periodicC19Geometry L))
      old (occupiedUniformPerturbation L eps)).chi site 0 -
    (LeanGauge.advance (1 / 19) (c19Bond (periodicC19Geometry L))
      old (occupiedUniformPerturbation L 0)).chi site 0 =
      -((((1 / 19 : ℝ) ^ 2 * 19 * (2 * eps + eps ^ 2) : ℝ) : ℂ)) := by
  have hacc (e : ℝ) :
      (LeanGauge.acceleration (occupiedUniformPerturbation L e)
        (c19Bond (periodicC19Geometry L))).chi site 0 =
        -((19 * (1 + e) ^ 2 : ℝ) : ℂ) := by
    have h := congrArg
      (fun v : VectorLayer (PeriodicCubicSite L) => (v site).2 0)
      (native_vector_force (periodicC19Geometry L)
        (occupiedUniformPerturbation L e))
    exact h.trans (occupied_uniform_perturbation_chi_force L e site)
  simp only [LeanGauge.advance]
  rw [hacc eps, hacc 0]
  simp [occupiedUniformPerturbation, stateOfLayer, calibrationLayer]
  ring

theorem occupied_uniform_perturbation_zero
    (L : ℕ) [NeZero L] :
    occupiedUniformPerturbation L 0 = occupiedUniformHistory L 0 := by
  rw [occupied_uniform_history_zero]
  have hp : (occupiedUniformPerturbation L 0).psi =
      (constantNativeState (![0, 1, 0] : C3) (![19, 0, 0] : C3)).psi := by
    funext site c
    fin_cases c <;>
      norm_num [occupiedUniformPerturbation, calibrationLayer,
        stateOfLayer, constantNativeState]
  have hc : (occupiedUniformPerturbation L 0).chi =
      (constantNativeState (![0, 1, 0] : C3) (![19, 0, 0] : C3)).chi := by
    funext site c
    fin_cases c <;>
      norm_num [occupiedUniformPerturbation, calibrationLayer,
        stateOfLayer, constantNativeState]
  exact congrArg₂ State.mk hp hc

/-- The exact orbit has a native predecessor, supplied by reversibility. -/
def occupiedOrbitPrior (L : ℕ) [NeZero L] :
    State (PeriodicCubicSite L) :=
  LeanGauge.advance (1 / 19) (c19Bond (periodicC19Geometry L))
    (occupiedUniformHistory L 1) (occupiedUniformHistory L 0)

theorem occupied_orbit_prior_step
    (L : ℕ) [NeZero L] :
    LeanGauge.advance (1 / 19) (c19Bond (periodicC19Geometry L))
      (occupiedOrbitPrior L) (occupiedUniformHistory L 0) =
      occupiedUniformHistory L 1 := by
  exact LeanGauge.advance_reverse (1 / 19)
    (c19Bond (periodicC19Geometry L))
    (occupiedUniformHistory L 1) (occupiedUniformHistory L 0)

/-- Exact live-χ response relative to the *same freely evolving history*,
with its native predecessor fixed. -/
theorem occupied_orbit_live_chi_kick
    (L : ℕ) [NeZero L] (eps : ℝ)
    (site : PeriodicCubicSite L) :
    (LeanGauge.advance (1 / 19) (c19Bond (periodicC19Geometry L))
      (occupiedOrbitPrior L) (occupiedUniformPerturbation L eps)).chi site 0 -
    (occupiedUniformHistory L 1).chi site 0 =
      -((((1 / 19 : ℝ) ^ 2 * 19 * (2 * eps + eps ^ 2) : ℝ) : ℂ)) := by
  rw [← occupied_orbit_prior_step L, ← occupied_uniform_perturbation_zero L]
  exact occupied_orbit_next_chi_kick L (occupiedOrbitPrior L) eps site

theorem occupied_orbit_perturbation_is_dirac_mode
    (L : ℕ) [NeZero L] (eps : ℝ) :
    occupiedUniformPerturbation L eps =
      stateLine (occupiedUniformHistory L 0)
        (periodicNativeTangentState (periodicC19ZeroMode L)
          secondDiracModePosition) eps := by
  rw [occupied_uniform_history_zero]
  have hp : (occupiedUniformPerturbation L eps).psi =
      (stateLine (constantNativeState (![0, 1, 0] : C3)
        (![19, 0, 0] : C3))
        (periodicNativeTangentState (periodicC19ZeroMode L)
          secondDiracModePosition) eps).psi := by
    funext site c
    fin_cases c <;>
      simp [occupiedUniformPerturbation, calibrationLayer,
        stateOfLayer, constantNativeState, stateLine,
        periodicNativeTangentState, periodicModeField,
        periodicC19ZeroMode, secondDiracModePosition,
        c3Line, c3Add, c3ScaleReal]
  have hc : (occupiedUniformPerturbation L eps).chi =
      (stateLine (constantNativeState (![0, 1, 0] : C3)
        (![19, 0, 0] : C3))
        (periodicNativeTangentState (periodicC19ZeroMode L)
          secondDiracModePosition) eps).chi := by
    funext site c
    fin_cases c <;>
      simp [occupiedUniformPerturbation, calibrationLayer,
        stateOfLayer, constantNativeState, stateLine,
        periodicNativeTangentState, periodicModeField,
        periodicC19ZeroMode, secondDiracModePosition,
        c3Line, c3Add, c3ScaleReal]
  exact congrArg₂ State.mk hp hc

/-- The actual registered free Dirac direction changes χ on the following
native layer of the occupied orbit. -/
theorem occupied_dirac_mode_live_chi_kick
    (L : ℕ) [NeZero L] (eps : ℝ)
    (site : PeriodicCubicSite L) :
    (LeanGauge.advance (1 / 19) (c19Bond (periodicC19Geometry L))
      (occupiedOrbitPrior L)
      (stateLine (occupiedUniformHistory L 0)
        (periodicNativeTangentState (periodicC19ZeroMode L)
          secondDiracModePosition) eps)).chi site 0 -
    (occupiedUniformHistory L 1).chi site 0 =
      -((((1 / 19 : ℝ) ^ 2 * 19 * (2 * eps + eps ^ 2) : ℝ) : ℂ)) := by
  rw [← occupied_orbit_perturbation_is_dirac_mode L eps]
  exact occupied_orbit_live_chi_kick L eps site

/-- The exact coupled one-step tangent coefficient of the native χ update
is -2/19 for this registered occupied Dirac direction. -/
theorem occupied_dirac_mode_live_chi_tangent
    (L : ℕ) [NeZero L] (site : PeriodicCubicSite L) :
    AnalyticHasDerivAt
      (fun eps : ℝ =>
        ((LeanGauge.advance (1 / 19)
          (c19Bond (periodicC19Geometry L)) (occupiedOrbitPrior L)
          (stateLine (occupiedUniformHistory L 0)
            (periodicNativeTangentState (periodicC19ZeroMode L)
              secondDiracModePosition) eps)).chi site 0 -
          (occupiedUniformHistory L 1).chi site 0).re)
      (-(2 / 19 : ℝ)) 0 := by
  have hfun :
      (fun eps : ℝ =>
        ((LeanGauge.advance (1 / 19)
          (c19Bond (periodicC19Geometry L)) (occupiedOrbitPrior L)
          (stateLine (occupiedUniformHistory L 0)
            (periodicNativeTangentState (periodicC19ZeroMode L)
              secondDiracModePosition) eps)).chi site 0 -
          (occupiedUniformHistory L 1).chi site 0).re) =
      (fun eps : ℝ => -(1 / 19 : ℝ) * (2 * eps + eps ^ 2)) := by
    funext eps
    rw [occupied_dirac_mode_live_chi_kick]
    norm_num [← Complex.ofReal_pow]
  rw [hfun]
  convert (HasDerivAt.const_mul (-(1 / 19 : ℝ))
    ((HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id (0 : ℝ))).add
      (hasDerivAt_pow 2 (0 : ℝ)))) using 1
  · funext eps
    simp only [Pi.add_apply, id_eq]
  · norm_num

/-- The free Ψ-only Dirac sector does not remain χ-free at first order on
this freely evolving occupied orbit. Any occupied four-component readout
must therefore derive and include the regulator response. -/
theorem occupied_free_dirac_chi_closed_fails
    (L : ℕ) [NeZero L] (site : PeriodicCubicSite L) :
    ¬ AnalyticHasDerivAt
      (fun eps : ℝ =>
        ((LeanGauge.advance (1 / 19)
          (c19Bond (periodicC19Geometry L)) (occupiedOrbitPrior L)
          (stateLine (occupiedUniformHistory L 0)
            (periodicNativeTangentState (periodicC19ZeroMode L)
              secondDiracModePosition) eps)).chi site 0 -
          (occupiedUniformHistory L 1).chi site 0).re)
      0 0 := by
  intro hclosed
  have h := hclosed.unique (occupied_dirac_mode_live_chi_tangent L site)
  norm_num at h

end
end LeanWeakForce
