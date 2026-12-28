import LeanWeakForceDerivation.OccupiedTiltedOrbit

/-! A χ-adapted two-channel phase-space coordinate map on the exact occupied
two-polarization orbit. This is a candidate spinor readout, not a proved
intertwiner with the occupied native tangent. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site : Type}

/-- The second transverse matter amplitude, with the orientation chosen
to recover native Ψ component one at the original axial χ vacuum. -/
def occupiedFrameSecond (chi psi : C3) : ℂ :=
  (chi 2 * psi 1 - chi 1 * psi 2) / 19

def occupiedFrameParallel (chi psi : C3) : ℂ :=
  (star (chi 1) * psi 1 + star (chi 2) * psi 2) / 19

/-- With the occupied orbit's native χ magnitude, the side and parallel
coordinates reconstruct the two matter components without loss. -/
theorem occupied_frame_inverse (chi psi : C3)
    (hnorm : star (chi 1) * chi 1 + star (chi 2) * chi 2 = 361) :
    (star (chi 2) * occupiedFrameSecond chi psi +
        chi 1 * occupiedFrameParallel chi psi) / 19 = psi 1 ∧
      (-star (chi 1) * occupiedFrameSecond chi psi +
        chi 2 * occupiedFrameParallel chi psi) / 19 = psi 2 := by
  constructor
  · calc
      _ = ((star (chi 1) * chi 1 + star (chi 2) * chi 2) / 361) * psi 1 := by
        unfold occupiedFrameSecond occupiedFrameParallel
        ring
      _ = psi 1 := by rw [hnorm]; norm_num
  · calc
      _ = ((star (chi 1) * chi 1 + star (chi 2) * chi 2) / 361) * psi 2 := by
        unfold occupiedFrameSecond occupiedFrameParallel
        ring
      _ = psi 2 := by rw [hnorm]; norm_num

/-- Product-rule velocity of the same χ-following transverse amplitude.
The χ velocity is native data and is not discarded. This is the algebraic
phase-space differential; the exact centered lattice readout follows. -/
def occupiedFrameSecondVelocity (chi chiDot psi psiDot : C3) : ℂ :=
  (chi 2 * psiDot 1 - chi 1 * psiDot 2 +
    chiDot 2 * psi 1 - chiDot 1 * psi 2) / 19

/-- Exact native centered difference, with both neighboring committed χ
and Ψ layers. It is not a continuum derivative inserted into the update. -/
def occupiedFrameCenteredVelocity (h : ℂ)
    (chiPast chiFuture psiPast psiFuture : C3) : ℂ :=
  (occupiedFrameSecond chiFuture psiFuture -
    occupiedFrameSecond chiPast psiPast) / (2 * h)

/-- The centered discrete product rule uses midpoint fields and native
centered differences. It keeps the change of frame explicitly. -/
theorem occupied_frame_centered_product_rule (h : ℂ)
    (chiPast chiFuture psiPast psiFuture : C3) :
    occupiedFrameCenteredVelocity h chiPast chiFuture psiPast psiFuture =
      occupiedFrameSecondVelocity
        (fun k => (chiFuture k + chiPast k) / 2)
        (fun k => (chiFuture k - chiPast k) / (2 * h))
        (fun k => (psiFuture k + psiPast k) / 2)
        (fun k => (psiFuture k - psiPast k) / (2 * h)) := by
  unfold occupiedFrameCenteredVelocity occupiedFrameSecondVelocity occupiedFrameSecond
  ring

/-- The local χ-adapted two-channel position and velocity, read from the
complete native Ψ–χ phase space. -/
def occupiedFramePhase (q : State Site) (v : Velocity Site) (i : Site) :
    UniformTwoChannelPhase :=
  (![q.psi i 0, occupiedFrameSecond (q.chi i) (q.psi i)],
   ![v.psiDot i 0,
     occupiedFrameSecondVelocity (q.chi i) (v.chiDot i)
       (q.psi i) (v.psiDot i)])

/-- This four-component object uses the pinned free algebra on the
χ-adapted native coordinates. The equation-of-motion claim is separate. -/
def occupiedFrameSpinor (q : State Site) (v : Velocity Site) (i : Site) :
    CubicalCell4 :=
  cubicalPhaseReadout 19 0 0 0 (occupiedFramePhase q v i)

/-- A four-component candidate read directly from three successive layers
of the exact freely evolving occupied orbit. Its dynamical intertwining is
not assumed by this definition. -/
def occupiedOrbitFramePhase (n : ℕ) (i : PeriodicCubicSite 4) :
    UniformTwoChannelPhase :=
  let past := freelyTiltedOccupied n
  let now := freelyTiltedOccupied (n+1)
  let future := freelyTiltedOccupied (n+2)
  let h : ℂ := 1 / 19
  (![now.psi i 0, occupiedFrameSecond (now.chi i) (now.psi i)],
   ![(future.psi i 0 - past.psi i 0) / (2 * h),
     occupiedFrameCenteredVelocity h (past.chi i) (future.chi i)
       (past.psi i) (future.psi i)])

def occupiedOrbitFrameSpinor (n : ℕ) (i : PeriodicCubicSite 4) : CubicalCell4 :=
  cubicalPhaseReadout 19 0 0 0 (occupiedOrbitFramePhase n i)

theorem occupied_frame_axial_free_limit (q : State Site) (v : Velocity Site)
    (i : Site)
    (hχ1 : q.chi i 1 = 0) (hχ2 : q.chi i 2 = 19)
    (hχdot1 : v.chiDot i 1 = 0) (hχdot2 : v.chiDot i 2 = 0) :
    occupiedFramePhase q v i =
      (![q.psi i 0, q.psi i 1], ![v.psiDot i 0, v.psiDot i 1]) := by
  apply Prod.ext <;> funext c <;> fin_cases c <;>
    simp [occupiedFramePhase, occupiedFrameSecond,
      occupiedFrameSecondVelocity, hχ1, hχ2, hχdot1, hχdot2]

theorem occupied_frame_orbit_chi_norm (n : ℕ) (i : PeriodicCubicSite 4) :
    star ((freelyTiltedOccupied n).chi i 1) *
        (freelyTiltedOccupied n).chi i 1 +
      star ((freelyTiltedOccupied n).chi i 2) *
        (freelyTiltedOccupied n).chi i 2 = (361 : ℂ) := by
  have h := freely_tilted_occupied_density n i
  have h1 : star ((freelyTiltedOccupied n).chi i 1) *
      (freelyTiltedOccupied n).chi i 1 =
        ((Complex.normSq ((freelyTiltedOccupied n).chi i 1) : ℝ) : ℂ) := by
    simpa [mul_comm] using Complex.mul_conj ((freelyTiltedOccupied n).chi i 1)
  have h2 : star ((freelyTiltedOccupied n).chi i 2) *
      (freelyTiltedOccupied n).chi i 2 =
        ((Complex.normSq ((freelyTiltedOccupied n).chi i 2) : ℝ) : ℂ) := by
    simpa [mul_comm] using Complex.mul_conj ((freelyTiltedOccupied n).chi i 2)
  calc
    _ = ((Complex.normSq ((freelyTiltedOccupied n).chi i 1) : ℝ) : ℂ) +
        ((Complex.normSq ((freelyTiltedOccupied n).chi i 2) : ℝ) : ℂ) := by
      rw [h1, h2]
    _ = 361 := by rw [h.2.1, h.2.2]; norm_num

/-- The exact rotating occupied background itself occupies one framed
transverse matter channel. Its χ tilt does not create the other channel. -/
theorem occupied_orbit_second_channel_zero (n : ℕ)
    (i : PeriodicCubicSite 4) :
    (occupiedOrbitFramePhase n i).1 1 = 0 ∧
      (occupiedOrbitFramePhase n i).2 1 = 0 := by
  simp [occupiedOrbitFramePhase, occupiedFrameCenteredVelocity,
    occupiedFrameSecond, freelyTiltedOccupied, periodicTwoChi,
    twoChiHistory, twoChiLayer, stateOfLayer]

/-- Any four-component algebraic readout with its second native transverse
phase channel empty has the first cubical spin eigenvalue. -/
theorem occupied_frame_one_channel_spin (phase : UniformTwoChannelPhase)
    (hp : phase.1 1 = 0) (hv : phase.2 1 = 0) :
    standardCubicalSpin 0 (cubicalPhaseReadout 19 0 0 0 phase) =
      fun c => (-1 / 2 : ℂ) * cubicalPhaseReadout 19 0 0 0 phase c := by
  funext c
  fin_cases c <;>
    norm_num [standardCubicalSpin, standardCubicalPlaneBivector,
      standardCubicalGamma, native_cubical_spin_scale_eq_half,
      cubicalStandardAlphaX, cubicalStandardAlphaY, cubicalStandardAlphaZ,
      cubicalPhaseReadout, cubicalPhaseLower, cubicalSpatialLower,
      cubicalStandardSpatial, hp, hv, Complex.I_sq] <;>
    ring_nf <;> norm_num [Complex.I_sq]
  all_goals abel

/-- The exact occupied orbit stays in one algebraic spin channel under
this candidate readout. This does not certify its Dirac intertwining. -/
theorem occupied_orbit_candidate_spin (n : ℕ) (i : PeriodicCubicSite 4) :
    standardCubicalSpin 0 (occupiedOrbitFrameSpinor n i) =
      fun c => (-1 / 2 : ℂ) * occupiedOrbitFrameSpinor n i c := by
  exact occupied_frame_one_channel_spin _
    (occupied_orbit_second_channel_zero n i).1
    (occupied_orbit_second_channel_zero n i).2

end
end LeanWeakForce
