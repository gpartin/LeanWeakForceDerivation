import LeanWeakForceDerivation.OccupiedTiltedReadout

/-! Exact frequency response of the occupied two-polarization C19 orbit. -/

namespace LeanWeakForce
open LeanDirac C19Core.CoarseGraining

variable {Site : Type}

/-- A matter position and velocity confined to the first native transverse
channel has the same proposed four-component readout for every χ orientation
and χ velocity. -/
theorem occupied_frame_blind_to_chi_on_first_channel
    (q : State Site) (v : Velocity Site) (i : Site)
    (hq₁ : q.psi i 1 = 0) (hq₂ : q.psi i 2 = 0)
    (hv₁ : v.psiDot i 1 = 0) (hv₂ : v.psiDot i 2 = 0) :
    occupiedFramePhase q v i =
      (![q.psi i 0, 0], ![v.psiDot i 0, 0]) := by
  apply Prod.ext <;> funext c <;> fin_cases c <;>
    simp [occupiedFramePhase, occupiedFrameSecond,
      occupiedFrameSecondVelocity, hq₁, hq₂, hv₁, hv₂]

/-- The native matter acceleration distinguishes two χ allocations at
the same matter density and the same total χ density. This does not rule
out a χ-dependent occupied Dirac readout. -/
theorem occupied_polarization_rate_difference :
    twoChiPsiRate 1 361 4 48 - twoChiPsiRate 1 361 1 48 =
      (144 : ℝ) / 361 := by
  norm_num [twoChiPsiRate]

/-- The coefficient above is the actual first matter-force component of
the unchanged pinned C19Core action, for arbitrary complex amplitudes. -/
theorem occupied_two_chi_native_matter_force (a b c : ℂ)
    (i : PeriodicCubicSite 4) :
    (vectorForce (periodicC19Geometry 4)
      (twoChiLayer (axisWave 4) a b c) i).1 0 =
      (-(twoChiPsiRate (Complex.normSq a)
        (Complex.normSq b + Complex.normSq c)
        (Complex.normSq b) 48 : ℝ) • a) * axisWave 4 i := by
  have h := twoChi_vector_force (periodicC19Geometry 4) (axisWave 4)
    24 48 (axisWave_norm 4)
    (by simpa [four_site_stencil, Complex.real_smul] using axisWave_stencil 4)
    (by simpa [four_site_double_stencil, Complex.real_smul] using axisWave_square_stencil 4)
    a b c
  have hi := congrArg (fun (f : VectorLayer (PeriodicCubicSite 4)) => (f i).1 0) h
  simpa only [twoChiLayer, Matrix.cons_val_zero] using hi

/-- Two tilted occupied configurations have identical matter and total χ
density, yet the same native force changes by this exact amount. -/
theorem occupied_fixed_density_force_difference (i : PeriodicCubicSite 4) :
    (vectorForce (periodicC19Geometry 4)
      (twoChiLayer (axisWave 4) 1 2 (Real.sqrt 357)) i).1 0 -
    (vectorForce (periodicC19Geometry 4)
      (twoChiLayer (axisWave 4) 1 1 (Real.sqrt 360)) i).1 0 =
      (-(144 / 361 : ℝ) • (1 : ℂ)) * axisWave 4 i := by
  rw [occupied_two_chi_native_matter_force,
    occupied_two_chi_native_matter_force]
  have h360 : Complex.normSq (Real.sqrt 360 : ℂ) = 360 := by
    norm_num [Complex.normSq_ofReal]
  have h357 : Complex.normSq (Real.sqrt 357 : ℂ) = 357 := by
    norm_num [Complex.normSq_ofReal]
  norm_num [h360, h357, twoChiPsiRate, Complex.real_smul]
  ring

end LeanWeakForce
