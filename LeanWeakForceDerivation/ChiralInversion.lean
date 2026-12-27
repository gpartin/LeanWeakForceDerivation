import LeanWeakForceDerivation.CubicInversion
import LeanDirac.FirstPrinciplesFreeDirac

/-! The derived free-Dirac chiral algebra, kept distinct from native site inversion. -/

namespace LeanWeakForce

open LeanDirac

noncomputable section

/-- The chiral operator is the oriented product of the three derived cubical
transport matrices. It is a readout operator, not a native force. -/
def cubicalChirality (z : CubicalCell4) : CubicalCell4 :=
  fun c => -Complex.I *
    cubicalStandardAlphaX (cubicalStandardAlphaY (cubicalStandardAlphaZ z)) c

/-- In the registered standard Dirac coordinates the cubical product exchanges
the upper and lower two components. -/
theorem cubical_chirality_components (z : CubicalCell4) :
    cubicalChirality z = fun c =>
      if c = 0 then z 2 else if c = 1 then z 3 else if c = 2 then z 0 else z 1 := by
  funext c
  fin_cases c <;>
    simp [cubicalChirality, cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ] <;> ring_nf <;> simp [Complex.I_sq]

theorem cubical_chirality_anticommutes_beta (z : CubicalCell4) :
    cubicalChirality (cubicalStandardBeta z) =
      fun c => -cubicalStandardBeta (cubicalChirality z) c := by
  funext c
  fin_cases c <;>
    simp [cubicalChirality, cubicalStandardBeta, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ]

def cubicalLeft (z : CubicalCell4) : CubicalCell4 :=
  fun c => (z c - cubicalChirality z c) / 2

def cubicalRight (z : CubicalCell4) : CubicalCell4 :=
  fun c => (z c + cubicalChirality z c) / 2

/-- The actual derived free-spinor parity exchanges the two chiral readouts. -/
theorem free_parity_exchanges_chirality (z : CubicalCell4) :
    cubicalLeft (cubicalStandardBeta z) =
      cubicalStandardBeta (cubicalRight z) ∧
    cubicalRight (cubicalStandardBeta z) =
      cubicalStandardBeta (cubicalLeft z) := by
  constructor <;> funext c <;> fin_cases c <;>
    simp [cubicalLeft, cubicalRight, cubicalChirality, cubicalStandardBeta,
      cubicalStandardAlphaX, cubicalStandardAlphaY, cubicalStandardAlphaZ] <;> ring

/-- Specialization to the registered action-derived phase-space readout. -/
theorem native_free_readout_parity_exchanges_chirality
    (r : ℝ) (momentum : LatticeMomentum) (phase : UniformTwoChannelPhase) :
    cubicalLeft (cubicalStandardBeta (uniformActionToStandardDirac r momentum phase)) =
      cubicalStandardBeta (cubicalRight (uniformActionToStandardDirac r momentum phase)) :=
  (free_parity_exchanges_chirality _).1

/-- A spatially uniform native field is fixed by the actual site inversion. -/
theorem native_site_inversion_fixes_uniform_state
    (L : ℕ) (psi chi : Fin 3 → ℂ) :
    pullState (siteInversion L)
      (State.mk (fun _ => psi) (fun _ => chi)) =
      State.mk (fun _ => psi) (fun _ => chi) := by
  rfl

theorem native_site_inversion_fixes_uniform_velocity
    (L : ℕ) (psiDot chiDot : Fin 3 → ℂ) :
    pullVelocity (siteInversion L)
      (Velocity.mk (fun _ => psiDot) (fun _ => chiDot)) =
      Velocity.mk (fun _ => psiDot) (fun _ => chiDot) := by
  rfl

/-- At zero momentum, the registered lossless phase-space readout has a
state on which the derived Dirac parity is nontrivial. Thus pure spatial
pullback of a uniform native state cannot, by itself, equal Dirac parity on
the entire readout. -/
theorem zero_momentum_readout_parity_not_identity :
    ∃ phase : UniformTwoChannelPhase,
      cubicalStandardBeta
          (uniformActionToStandardDirac 1 (fun _ => 0) phase) ≠
        uniformActionToStandardDirac 1 (fun _ => 0) phase := by
  let z : CubicalCell4 := fun c => if c = 0 then 1 else if c = 2 then 1 else 0
  obtain ⟨phase, hphase⟩ :=
    (uniform_action_to_standard_bijective 1 (by norm_num) (fun _ => 0)).2 z
  refine ⟨phase, ?_⟩
  intro h
  rw [hphase] at h
  have h2 := congrFun h 2
  norm_num [z, cubicalStandardBeta] at h2

end
end LeanWeakForce
