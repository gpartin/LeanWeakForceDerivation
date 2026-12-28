import LeanWeakForceDerivation.OccupiedChiFrame

/-! One exact, freely evolving occupied state with two χ polarizations.
Both native fields follow the pinned C19Core action at every layer. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

theorem four_site_angle : axisAngle 4 = Real.pi / 2 := by
  unfold axisAngle
  ring

theorem four_site_stencil :
    axisStencilRate (axisAngle 4) = 24 := by
  rw [four_site_angle]
  norm_num [axisStencilRate]

theorem four_site_double_stencil :
    axisStencilRate (2 * axisAngle 4) = 48 := by
  rw [four_site_angle]
  rw [show 2 * (Real.pi / 2) = Real.pi by ring]
  norm_num [axisStencilRate]

def freelyTiltedOccupied : ℕ → State (PeriodicCubicSite 4) :=
  periodicTwoChi 4 1 1 360 (1 / 19)

/-- A second freely evolving member with the same total χ density and
matter density, but a different split between the two χ polarizations. -/
def freelyTiltedOccupiedAlt : ℕ → State (PeriodicCubicSite 4) :=
  periodicTwoChi 4 1 4 357 (1 / 19)

private theorem freely_tilted_rates :
    0 ≤ centeredPhaseRateSq (1 / 19)
      (twoChiPsiRate 1 (1+360) 1 (axisStencilRate (2*axisAngle 4))) ∧
    0 ≤ centeredPhaseRateSq (1 / 19)
      (twoChiProbeRate 1 (1+360) (axisStencilRate (axisAngle 4))
        (axisStencilRate (2*axisAngle 4))) ∧
    0 ≤ centeredPhaseRateSq (1 / 19)
      (twoChiReferenceRate 1 (1+360) (axisStencilRate (axisAngle 4))) := by
  rw [four_site_stencil, four_site_double_stencil]
  norm_num [centeredPhaseRateSq, twoChiPsiRate, twoChiProbeRate,
    twoChiReferenceRate, calibrationWell]

/-- A declared nonuniform, Ψ-occupied state on which both native fields
advance freely for every layer. No held χ or external source occurs. -/
theorem freely_tilted_occupied_exact (n : ℕ) :
    LeanGauge.advance (1 / 19) (c19Bond (periodicC19Geometry 4))
      (freelyTiltedOccupied n) (freelyTiltedOccupied (n+1)) =
        freelyTiltedOccupied (n+2) := by
  exact periodic_twoChi_exact 4 1 1 360 (1 / 19)
    (by norm_num) (by norm_num) (by norm_num)
    freely_tilted_rates.1 freely_tilted_rates.2.1
    freely_tilted_rates.2.2 n

private theorem freely_tilted_alt_rates :
    0 ≤ centeredPhaseRateSq (1 / 19)
      (twoChiPsiRate 1 (4+357) 4 (axisStencilRate (2*axisAngle 4))) ∧
    0 ≤ centeredPhaseRateSq (1 / 19)
      (twoChiProbeRate 1 (4+357) (axisStencilRate (axisAngle 4))
        (axisStencilRate (2*axisAngle 4))) ∧
    0 ≤ centeredPhaseRateSq (1 / 19)
      (twoChiReferenceRate 1 (4+357) (axisStencilRate (axisAngle 4))) := by
  rw [four_site_stencil, four_site_double_stencil]
  norm_num [centeredPhaseRateSq, twoChiPsiRate, twoChiProbeRate,
    twoChiReferenceRate, calibrationWell]

theorem freely_tilted_occupied_alt_exact (n : ℕ) :
    LeanGauge.advance (1 / 19) (c19Bond (periodicC19Geometry 4))
      (freelyTiltedOccupiedAlt n) (freelyTiltedOccupiedAlt (n+1)) =
        freelyTiltedOccupiedAlt (n+2) := by
  exact periodic_twoChi_exact 4 1 4 357 (1 / 19)
    (by norm_num) (by norm_num) (by norm_num)
    freely_tilted_alt_rates.1 freely_tilted_alt_rates.2.1
    freely_tilted_alt_rates.2.2 n

/-- Positive matter at every site and layer, with both χ polarizations
present. Their total χ density is the native 19² at every site and layer. -/
theorem freely_tilted_occupied_density (n : ℕ) (i : PeriodicCubicSite 4) :
    Complex.normSq ((freelyTiltedOccupied n).psi i 0) = 1 ∧
    Complex.normSq ((freelyTiltedOccupied n).chi i 1) = 1 ∧
    Complex.normSq ((freelyTiltedOccupied n).chi i 2) = 360 := by
  have hp := clock_norm 1 (1 / 19)
    (twoChiPsiRate 1 (1+360) 1 (axisStencilRate (2*axisAngle 4)))
    n freely_tilted_rates.1
  have hb := clock_norm 1 (1 / 19)
    (twoChiProbeRate 1 (1+360) (axisStencilRate (axisAngle 4))
      (axisStencilRate (2*axisAngle 4)))
    n freely_tilted_rates.2.1
  have hc := clock_norm 360 (1 / 19)
    (twoChiReferenceRate 1 (1+360) (axisStencilRate (axisAngle 4)))
    n freely_tilted_rates.2.2
  have hu := axisWave_norm 4 i
  simp only [freelyTiltedOccupied, periodicTwoChi, twoChiHistory,
    stateOfLayer, twoChiLayer, Matrix.cons_val_zero]
  simp only [Complex.normSq_mul]
  constructor
  · simpa [hu] using hp
  constructor
  · simpa [hu] using hb
  · simpa [hu, Complex.normSq_ofReal,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 360)] using hc

end
end LeanWeakForce
