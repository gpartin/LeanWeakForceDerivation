import LeanWeakForceDerivation.ChiralInversion

/-! Necessary internal transformation of the registered free cubical readout.
This module does not identify that transformation with pure native site pullback. -/

namespace LeanWeakForce

open LeanDirac

noncomputable section

/-- The corner-degree grading compensates reversal of every oriented cube
incidence direction. This is the eight-corner origin of free Dirac parity. -/
theorem corner_degree_parity_reverses_incidence
    (px py pz : ℂ) (a : CubicalCell8) :
    cubicalBeta (cubicalIncidenceLinear px py pz a) =
      cubicalIncidenceLinear (-px) (-py) (-pz) (cubicalBeta a) := by
  funext c
  fin_cases c <;>
    simp [cubicalBeta, cubicalIncidenceLinear, cubicalGamma,
      cubicalIncidenceSign, cubicalFlip, cubicalFlip0, cubicalFlip1,
      cubicalFlip2, cubicalBit0, cubicalBit1, cubicalBit2] <;> ring

/-- The unchanged cubical mass-and-transport operator is covariant under
momentum reversal together with the internally derived degree grading. -/
theorem cubical_hamiltonian_internal_inversion
    (mass px py pz : ℂ) (a : CubicalCell8) :
    cubicalBeta (cubicalNativeHamiltonian mass px py pz a) =
      cubicalNativeHamiltonian mass (-px) (-py) (-pz) (cubicalBeta a) := by
  funext c
  fin_cases c <;>
    simp [cubicalBeta, cubicalNativeHamiltonian, cubicalNativeSpatial,
      cubicalIncidenceLinear, cubicalGamma, cubicalIncidenceSign,
      cubicalFlip, cubicalFlip0, cubicalFlip1, cubicalFlip2,
      cubicalBit0, cubicalBit1, cubicalBit2] <;> ring

/-- In either registered four-component flavor copy, the eight-corner
grading becomes the same derived spinor parity. -/
theorem corner_grading_swaps_chirality_in_both_copies
    (z : CubicalCell4) :
    (cubicalBeta (cubicalDiracEmbedMinus (cubicalLeft z)) =
      cubicalDiracEmbedMinus (cubicalRight (cubicalStandardBeta z))) ∧
    (cubicalBeta (cubicalDiracEmbedPlus (cubicalLeft z)) =
      cubicalDiracEmbedPlus (cubicalRight (cubicalStandardBeta z))) := by
  constructor
  · rw [cubical_beta_intertwines_minus]
    rw [(free_parity_exchanges_chirality z).2]
  · rw [cubical_beta_intertwines_plus]
    rw [(free_parity_exchanges_chirality z).2]

/-- The unique phase-space coordinates that would represent cubical degree
parity after spatial momentum reversal. This is reconstructed from the
registered lossless readout, not installed as a native update rule. -/
def requiredInternalParity
    (mass px py pz : ℂ) (phase : UniformTwoChannelPhase) :
    UniformTwoChannelPhase :=
  cubicalPhaseReadoutInverse mass (-px) (-py) (-pz)
    (cubicalStandardBeta (cubicalPhaseReadout mass px py pz phase))

theorem required_internal_parity_readout
    (mass px py pz : ℂ) (hmass : mass ≠ 0)
    (phase : UniformTwoChannelPhase) :
    cubicalPhaseReadout mass (-px) (-py) (-pz)
        (requiredInternalParity mass px py pz phase) =
      cubicalStandardBeta (cubicalPhaseReadout mass px py pz phase) := by
  exact cubical_phase_readout_right_inverse mass (-px) (-py) (-pz)
    hmass (cubicalStandardBeta (cubicalPhaseReadout mass px py pz phase))

theorem required_internal_parity_unique
    (mass px py pz : ℂ) (hmass : mass ≠ 0)
    (phase candidate : UniformTwoChannelPhase)
    (hreadout :
      cubicalPhaseReadout mass (-px) (-py) (-pz) candidate =
        cubicalStandardBeta (cubicalPhaseReadout mass px py pz phase)) :
    candidate = requiredInternalParity mass px py pz phase := by
  apply cubical_phase_readout_injective mass (-px) (-py) (-pz) hmass
  rw [hreadout]
  exact (required_internal_parity_readout mass px py pz hmass phase).symm

/-- The reconstructed internal position is the original velocity-dependent
lower coordinate. Thus parity of the derived free spinor genuinely mixes the
native position and motion coordinates. -/
theorem required_internal_parity_position
    (mass px py pz : ℂ) (phase : UniformTwoChannelPhase) :
    (requiredInternalParity mass px py pz phase).1 =
      cubicalPhaseLower mass px py pz phase := by
  funext c
  fin_cases c <;>
    simp [requiredInternalParity, cubicalPhaseReadoutInverse,
      cubicalStandardPosition, cubicalStandardBeta,
      cubicalPhaseReadout] <;> ring

theorem cubical_spatial_lower_reverse
    (px py pz : ℂ) (position : UniformCell2) :
    cubicalSpatialLower (-px) (-py) (-pz) position =
      fun c => -cubicalSpatialLower px py pz position c := by
  funext c
  fin_cases c <;>
    simp [cubicalSpatialLower,
      oriented_cubical_spatial_coordinates_eq_standard,
      cubicalStandardSpatial, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ,
      cubicalUpperEmbedding] <;> ring

theorem standard_lower_of_parity_readout
    (mass px py pz : ℂ) (phase : UniformTwoChannelPhase) :
    cubicalStandardLower
        (cubicalStandardBeta (cubicalPhaseReadout mass px py pz phase)) =
      phase.1 := by
  funext c
  fin_cases c <;>
    simp [cubicalStandardLower, cubicalStandardBeta,
      cubicalPhaseReadout]

/-- The necessary internal velocity combines the old position and oriented
spatial response. In particular, at zero momentum it is `-i * mass *
position`, rather than an unchanged velocity. -/
theorem required_internal_parity_velocity
    (mass px py pz : ℂ) (phase : UniformTwoChannelPhase) :
    (requiredInternalParity mass px py pz phase).2 =
      fun c => -Complex.I *
        (mass * phase.1 c +
          cubicalSpatialLower px py pz
            (cubicalPhaseLower mass px py pz phase) c) := by
  funext c
  simp only [requiredInternalParity, cubicalPhaseReadoutInverse]
  rw [congrFun (standard_lower_of_parity_readout mass px py pz phase) c]
  have hp := required_internal_parity_position mass px py pz phase
  simp only [requiredInternalParity, cubicalPhaseReadoutInverse] at hp
  rw [hp]
  rw [congrFun (cubical_spatial_lower_reverse px py pz
    (cubicalPhaseLower mass px py pz phase)) c]
  ring

theorem cubical_spatial_lower_at_rest (position : UniformCell2) :
    cubicalSpatialLower 0 0 0 position = fun _ => 0 := by
  funext c
  fin_cases c <;>
    simp [cubicalSpatialLower,
      oriented_cubical_spatial_coordinates_eq_standard,
      cubicalStandardSpatial]

/-- At zero spatial momentum the unique internal parity turns old motion
into the new position, scaled by the mass frequency. -/
theorem required_internal_parity_rest_position
    (mass : ℂ) (phase : UniformTwoChannelPhase) :
    (requiredInternalParity mass 0 0 0 phase).1 =
      fun c => Complex.I * phase.2 c / mass := by
  rw [required_internal_parity_position]
  funext c
  simp [cubicalPhaseLower, cubical_spatial_lower_at_rest]

/-- The new rest velocity is the old position's restoring motion. -/
theorem required_internal_parity_rest_velocity
    (mass : ℂ) (phase : UniformTwoChannelPhase) :
    (requiredInternalParity mass 0 0 0 phase).2 =
      fun c => -Complex.I * mass * phase.1 c := by
  rw [required_internal_parity_velocity]
  funext c
  simp [cubical_spatial_lower_at_rest]
  ring

/-- Applying the necessary internal parity twice returns the original
phase-space state; the first application reverses all three momenta. -/
theorem required_internal_parity_involutive
    (mass px py pz : ℂ) (hmass : mass ≠ 0)
    (phase : UniformTwoChannelPhase) :
    requiredInternalParity mass (-px) (-py) (-pz)
        (requiredInternalParity mass px py pz phase) = phase := by
  apply cubical_phase_readout_injective mass px py pz hmass
  calc
    cubicalPhaseReadout mass px py pz
        (requiredInternalParity mass (-px) (-py) (-pz)
          (requiredInternalParity mass px py pz phase)) =
        cubicalStandardBeta
          (cubicalPhaseReadout mass (-px) (-py) (-pz)
            (requiredInternalParity mass px py pz phase)) := by
              simpa using required_internal_parity_readout mass (-px) (-py) (-pz)
                hmass (requiredInternalParity mass px py pz phase)
    _ = cubicalStandardBeta
          (cubicalStandardBeta (cubicalPhaseReadout mass px py pz phase)) := by
            rw [required_internal_parity_readout mass px py pz hmass phase]
    _ = cubicalPhaseReadout mass px py pz phase := by
          funext c
          fin_cases c <;> simp [cubicalStandardBeta]

/-- The required internal swap respects the native free oscillator at rest;
this checks the motion coordinate, not merely a static spinor identity. -/
theorem required_internal_parity_commutes_rest_motion
    (mass : ℂ) (hmass : mass ≠ 0)
    (phase : UniformTwoChannelPhase) :
    requiredInternalParity mass 0 0 0
        (uniformTwoChannelKleinGordonVector mass 0 0 0 phase) =
      uniformTwoChannelKleinGordonVector mass 0 0 0
        (requiredInternalParity mass 0 0 0 phase) := by
  apply Prod.ext
  · rw [required_internal_parity_rest_position]
    funext c
    simp [uniformTwoChannelKleinGordonVector,
      required_internal_parity_rest_velocity]
    field_simp [hmass]
  · rw [required_internal_parity_rest_velocity]
    funext c
    simp [uniformTwoChannelKleinGordonVector,
      required_internal_parity_rest_position]
    field_simp [hmass]

end
end LeanWeakForce
