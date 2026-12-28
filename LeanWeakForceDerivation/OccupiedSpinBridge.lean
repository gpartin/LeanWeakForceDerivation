import LeanWeakForceDerivation.OccupiedTiltedMixing
import LeanWeakForceDerivation.OccupiedChiralDiagnostic
import LeanDirac.LorentzSpin

/-! The pinned free readout connects native transverse wave patterns to the
two spin directions. This does not extend that readout to occupied tilted χ. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

def nativeRestDown : UniformTwoChannelPhase :=
  uniformRestPositivePhase 19 (fun c => if c = 0 then 1 else 0)

def nativeRestUp : UniformTwoChannelPhase :=
  uniformRestPositivePhase 19 (fun c => if c = 1 then 1 else 0)

/-- The first spin pattern is an actual C³ matter-field tangent: it occupies
native Ψ component zero, with its matching native velocity. -/
theorem native_rest_down_field (L : ℕ) [NeZero L]
    (i : PeriodicCubicSite L) :
    (periodicNativeTangentState (periodicC19ZeroMode L) nativeRestDown.1).psi i 0 = 1 ∧
    (periodicNativeTangentState (periodicC19ZeroMode L) nativeRestDown.1).psi i 1 = 0 ∧
    (periodicNativeTangentVelocity (periodicC19ZeroMode L) nativeRestDown.2).psiDot i 0 =
      -Complex.I * 19 := by
  simp [periodicNativeTangentState, periodicNativeTangentVelocity,
    periodicModeField, periodicC19ZeroMode, nativeRestDown,
    uniformRestPositivePhase]

/-- The other pattern occupies native Ψ component one with the same
positive rest frequency, and receives the opposite spin readout below. -/
theorem native_rest_up_field (L : ℕ) [NeZero L]
    (i : PeriodicCubicSite L) :
    (periodicNativeTangentState (periodicC19ZeroMode L) nativeRestUp.1).psi i 0 = 0 ∧
    (periodicNativeTangentState (periodicC19ZeroMode L) nativeRestUp.1).psi i 1 = 1 ∧
    (periodicNativeTangentVelocity (periodicC19ZeroMode L) nativeRestUp.2).psiDot i 1 =
      -Complex.I * 19 := by
  simp [periodicNativeTangentState, periodicNativeTangentVelocity,
    periodicModeField, periodicC19ZeroMode, nativeRestUp,
    uniformRestPositivePhase]

theorem native_rest_down_readout :
    uniformActionToStandardDirac 19 (fun _ => 0) nativeRestDown =
      fun c => 2 * standardCell4Basis 0 c := by
  funext c
  fin_cases c <;>
    norm_num [uniformActionToStandardDirac, nativeRestDown,
      uniformRestPositivePhase,
      cubicalPhaseReadout, cubicalPhaseLower, cubicalSpatialLower,
      cubicalStandardSpatial, cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ, uniformContinuumPx, uniformContinuumPy,
      uniformContinuumPz, standardCell4Basis, Complex.I_sq] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem native_rest_up_readout :
    uniformActionToStandardDirac 19 (fun _ => 0) nativeRestUp =
      fun c => 2 * standardCell4Basis 1 c := by
  funext c
  fin_cases c <;>
    norm_num [uniformActionToStandardDirac, nativeRestUp,
      uniformRestPositivePhase,
      cubicalPhaseReadout, cubicalPhaseLower, cubicalSpatialLower,
      cubicalStandardSpatial, cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ, uniformContinuumPx, uniformContinuumPy,
      uniformContinuumPz, standardCell4Basis, Complex.I_sq] <;>
    ring_nf <;> norm_num [Complex.I_sq]

/-- The first native transverse wave pattern has spin minus one half in
the cube-derived free Dirac readout. -/
theorem native_rest_down_spin :
    standardCubicalSpin 0
        (uniformActionToStandardDirac 19 (fun _ => 0) nativeRestDown) =
      fun c => (-1 / 2 : ℂ) *
        uniformActionToStandardDirac 19 (fun _ => 0) nativeRestDown c := by
  rw [native_rest_down_readout]
  funext c
  fin_cases c <;>
    norm_num [standardCubicalSpin, standardCubicalPlaneBivector,
      standardCubicalGamma, native_cubical_spin_scale_eq_half,
      cubicalStandardAlphaX, cubicalStandardAlphaY, cubicalStandardAlphaZ,
      standardCell4Basis, Complex.I_sq]
  ring_nf
  norm_num [Complex.I_sq]

/-- The other native transverse wave pattern has spin plus one half. -/
theorem native_rest_up_spin :
    standardCubicalSpin 0
        (uniformActionToStandardDirac 19 (fun _ => 0) nativeRestUp) =
      fun c => (1 / 2 : ℂ) *
        uniformActionToStandardDirac 19 (fun _ => 0) nativeRestUp c := by
  rw [native_rest_up_readout]
  funext c
  fin_cases c <;>
    norm_num [standardCubicalSpin, standardCubicalPlaneBivector,
      standardCubicalGamma, native_cubical_spin_scale_eq_half,
      cubicalStandardAlphaX, cubicalStandardAlphaY, cubicalStandardAlphaZ,
      standardCell4Basis, Complex.I_sq]
  ring_nf
  norm_num [Complex.I_sq]

/-- The pure left and pure right free rest probes have the same positive
spin along this axis. Their distinct chirality was proved separately in
`rest_probes_chiral`; spin direction therefore does not determine chirality. -/
theorem chiral_rest_probes_share_spin :
    standardCubicalSpin 0 restLeftProbe =
        (fun c => (1 / 2 : ℂ) * restLeftProbe c) ∧
      standardCubicalSpin 0 restRightProbe =
        (fun c => (1 / 2 : ℂ) * restRightProbe c) := by
  constructor <;> funext c <;> fin_cases c <;>
    norm_num [standardCubicalSpin, standardCubicalPlaneBivector,
      standardCubicalGamma, native_cubical_spin_scale_eq_half,
      cubicalStandardAlphaX, cubicalStandardAlphaY, cubicalStandardAlphaZ,
      restLeftProbe, restRightProbe, Complex.I_sq]

/-- In the explicit channel-mixing witness the matter wave has a nonzero
component along the regulator direction. The established free spin readout
was derived for two transverse matter channels and an axial regulator. -/
theorem tilted_witness_has_longitudinal_overlap (i : PeriodicCubicSite 2) :
    star ((tiltedMatterLayer (fun _ => 1) (fun _ => 19)
      (periodicC19QuantizedMode 2 ![(1 : ZMod 2), 1, 1]).character i).2 0) *
      ((tiltedMatterLayer (fun _ => 1) (fun _ => 19)
      (periodicC19QuantizedMode 2 ![(1 : ZMod 2), 1, 1]).character i).1 0) =
        (19 : ℂ) := by
  norm_num [tiltedMatterLayer]

end
end LeanWeakForce
