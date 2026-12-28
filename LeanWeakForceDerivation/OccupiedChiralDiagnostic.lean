import LeanWeakForceDerivation.FullSpatialTangent
import LeanWeakForceDerivation.ChiralInversion
import LeanWeakForceDerivation.SymbolicResponse

/-! The exact free Dirac left/right data and their native phase-space inputs.
This is a diagnostic on the occupied tangent, not an interacting chiral
readout or a weak-current theorem. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

def restLeftProbe : CubicalCell4 :=
  fun c => if c = 1 then 1 else if c = 3 then -1 else 0

def restRightProbe : CubicalCell4 :=
  fun c => if c = 1 then 1 else if c = 3 then 1 else 0

theorem rest_probes_chiral :
    cubicalChirality restLeftProbe = -restLeftProbe ∧
    cubicalChirality restRightProbe = restRightProbe ∧
    cubicalStandardBeta restLeftProbe = restRightProbe := by
  constructor
  · funext c
    fin_cases c <;>
      simp [cubical_chirality_components, restLeftProbe]
  constructor
  · funext c
    fin_cases c <;>
      simp [cubical_chirality_components, restRightProbe]
  · funext c
    fin_cases c <;>
      simp [cubicalStandardBeta, restLeftProbe, restRightProbe]

def restLeftNativePhase : UniformTwoChannelPhase :=
  cubicalPhaseReadoutInverse 1 0 0 0 restLeftProbe

def restRightNativePhase : UniformTwoChannelPhase :=
  cubicalPhaseReadoutInverse 1 0 0 0 restRightProbe

/-- At rest, the pure chiral partners are different points of the native
position/velocity phase space. The left probe is a position disturbance;
the right probe is a velocity disturbance on the same matter channel. -/
theorem rest_chiral_native_inputs :
    restLeftNativePhase.1 = secondDiracModePosition ∧
    restLeftNativePhase.2 = (fun _ => 0) ∧
    restRightNativePhase.1 = (fun _ => 0) ∧
    restRightNativePhase.2 =
      (fun c => if c = 1 then -Complex.I else 0) := by
  constructor
  · funext c
    fin_cases c <;>
      norm_num [restLeftNativePhase, cubicalPhaseReadoutInverse,
        cubicalStandardPosition, restLeftProbe, secondDiracModePosition]
  constructor
  · funext c
    fin_cases c <;>
      simp [restLeftNativePhase, cubicalPhaseReadoutInverse,
        cubicalStandardLower,
        cubicalSpatialLower, cubicalStandardSpatial,
        restLeftProbe]
  constructor
  · funext c
    fin_cases c <;>
      norm_num [restRightNativePhase, cubicalPhaseReadoutInverse,
        cubicalStandardPosition, restRightProbe]
  · funext c
    fin_cases c <;>
      simp [restRightNativePhase, cubicalPhaseReadoutInverse,
        cubicalStandardLower,
        cubicalSpatialLower, cubicalStandardSpatial,
        restRightProbe]

theorem rest_right_native_velocity_nonzero :
    restRightNativePhase.2 1 ≠ 0 := by
  rw [rest_chiral_native_inputs.2.2.2]
  simp

theorem rest_right_native_position_zero
    (L : ℕ) [NeZero L] :
    vectorLayer (periodicNativeTangentState (periodicC19ZeroMode L)
      restRightNativePhase.1) = (fun _ => (0, 0)) := by
  rw [rest_chiral_native_inputs.2.2.1]
  funext site
  apply Prod.ext <;> funext c <;> fin_cases c <;>
    simp [vectorLayer, atSite, periodicNativeTangentState, periodicModeField]

theorem zero_direction_full_force {Site : Type}
    (g : C19Lattice Site) (q : VectorLayer Site)
    (i : Site) (k : Fin 3) :
    (fullForceTangent g q (fun _ => (0, 0)) i).1 k = 0 ∧
    (fullForceTangent g q (fun _ => (0, 0)) i).2 k = 0 := by
  have hz : ∀ eps : ℝ,
      fullFieldLine q (fun _ => (0, 0)) eps = q := by
    intro eps
    funext site
    apply Prod.ext <;> funext c <;> fin_cases c <;>
      simp [fullFieldLine, vectorLayer, atSite, stateLine,
        stateOfLayer, c3Line, c3Add, c3ScaleReal]
  have h := full_vectorForce_hasDerivAt g q (fun _ => (0, 0)) i k
  simp only [hz] at h
  constructor
  · exact h.1.unique (hasDerivAt_const (0 : ℝ) ((vectorForce g q i).1 k))
  · exact h.2.unique (hasDerivAt_const (0 : ℝ) ((vectorForce g q i).2 k))

/-- On the same exact occupied spatial wave, the free readout's pure-right
rest probe enters the *position-only force* with zero direction. This does
not say its native velocity is zero; `rest_chiral_native_inputs` proves it
is nonzero. -/
theorem right_rest_position_force_zero_on_occupied_wave
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (i : PeriodicCubicSite L) (k : Fin 3) :
    (fullForceTangent (periodicC19Geometry L)
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (vectorLayer (periodicNativeTangentState (periodicC19ZeroMode L)
        restRightNativePhase.1)) i).1 k = 0 ∧
    (fullForceTangent (periodicC19Geometry L)
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (vectorLayer (periodicNativeTangentState (periodicC19ZeroMode L)
        restRightNativePhase.1)) i).2 k = 0 := by
  rw [rest_right_native_position_zero]
  exact zero_direction_full_force _ _ i k

/-- A literal position-force subtraction on the same freely evolving
occupied wave collapses to the left position response, since the right
rest probe is a velocity perturbation. It is not a weak-current theorem. -/
theorem rest_position_force_difference_on_occupied_wave
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (i : PeriodicCubicSite L) (k : Fin 3) :
    (fullForceTangent (periodicC19Geometry L)
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (vectorLayer (periodicNativeTangentState (periodicC19ZeroMode L)
        restLeftNativePhase.1)) i).2 k -
    (fullForceTangent (periodicC19Geometry L)
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (vectorLayer (periodicNativeTangentState (periodicC19ZeroMode L)
        restRightNativePhase.1)) i).2 k =
    (fullForceTangent (periodicC19Geometry L)
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (vectorLayer (periodicNativeTangentState (periodicC19ZeroMode L)
        restLeftNativePhase.1)) i).2 k := by
  rw [(right_rest_position_force_zero_on_occupied_wave L h n i k).2]
  simp

/-- The native inversion-odd response on the same occupied wave is
exactly a comparison with the inverted background. Inversion has not
been identified with an interacting chiral readout. -/
theorem occupied_wave_inversion_response_is_background_mismatch
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (disturbance : State (PeriodicCubicSite L)) (eps : ℝ) :
    parityOddResponse L (periodicTwoChi L 1 0 361 h n) disturbance eps =
      potentialResponse L (periodicTwoChi L 1 0 361 h n) disturbance eps -
      potentialResponse L
        (pullState (siteInversion L) (periodicTwoChi L 1 0 361 h n))
        disturbance eps := by
  exact parity_odd_response_eq_background_mismatch L
    (periodicTwoChi L 1 0 361 h n) disturbance eps

/-- Previous layer compatible with the free readout's right-rest
position and velocity, using the native centered difference. -/
def rightRestPrevious (L : ℕ) [NeZero L] (h : ℝ) :
    VectorLayer (PeriodicCubicSite L) :=
  vectorLayer (periodicNativeTangentState (periodicC19ZeroMode L)
    (fun c => -(h : ℂ) * restRightNativePhase.2 c))

/-- In the full native tangent step on the exact occupied wave, the
right rest probe does advance. Its leading next-layer displacement
comes from its nonzero velocity. The position-only force test misses it. -/
theorem right_rest_velocity_advances_on_occupied_wave
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (i : PeriodicCubicSite L) :
    (fullStepTangent (periodicC19Geometry L) h
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (rightRestPrevious L h) (fun _ => (0, 0)) i).1 1 =
      -(h : ℂ) * Complex.I := by
  have hf := (zero_direction_full_force (periodicC19Geometry L)
    (vectorLayer (periodicTwoChi L 1 0 361 h n)) i 1).1
  have hp : (rightRestPrevious L h i).1 1 = (h : ℂ) * Complex.I := by
    simp [rightRestPrevious, vectorLayer, atSite,
      periodicNativeTangentState, periodicModeField,
      periodicC19ZeroMode, rest_chiral_native_inputs.2.2.2]
  simp [fullStepTangent, scalarCenteredStep, hf, hp]

end
end LeanWeakForce
