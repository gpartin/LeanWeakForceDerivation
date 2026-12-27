import LeanWeakForceDerivation.OccupiedCoupledBlock
import C19Core.Extensions.CoarseGraining.TwoChiWave
import C19Core.Extensions.CoarseGraining.AmplitudeTangent

/-! An exact nonuniform occupied Ψ–χ wave family and the pinned native
spatial tangent theorem. The polarization is invariant but contains only
one Ψ channel, so it does not alone establish a four-component chiral map. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

/-- The same unchanged native step admits a nonuniform occupied traveling
reference on every periodic C19 side length, with a positive timestep
selected only by the native centered-step admissibility inequalities. -/
theorem occupied_two_chi_wave_exists
    (L : ℕ) [NeZero L] :
    ∃ h : ℝ, 0 < h ∧ ∀ n : ℕ,
      LeanGauge.advance h (c19Bond (periodicC19Geometry L))
        (periodicTwoChi L 1 0 361 h n)
        (periodicTwoChi L 1 0 361 h (n + 1)) =
        periodicTwoChi L 1 0 361 h (n + 2) := by
  let A := axisStencilRate (axisAngle L)
  let D := axisStencilRate (2 * axisAngle L)
  have hA : 0 ≤ A := (axisStencilRate_bounds _).1
  have hD : 0 ≤ D := (axisStencilRate_bounds _).1
  have hK₁ : 0 ≤ twoChiPsiRate 1 (0 + 361) 0 D := by
    norm_num [twoChiPsiRate]
  have hK₂ : 0 ≤ twoChiProbeRate 1 (0 + 361) A D := by
    simp [twoChiProbeRate, twoChiReferenceRate, calibrationWell]
    positivity
  have hK₃ : 0 ≤ twoChiReferenceRate 1 (0 + 361) A := by
    simp [twoChiReferenceRate, calibrationWell]
    positivity
  obtain ⟨h, hh, ht₁, ht₂, ht₃⟩ :=
    positive_calibration_step _ _ _ hK₁ hK₂ hK₃
  refine ⟨h, hh, ?_⟩
  intro n
  exact periodic_twoChi_exact L 1 0 361 h
    (by norm_num) (by norm_num) (by norm_num)
    ht₁ ht₂ ht₃ n

/-- The three complex amplitudes of the exact occupied wave, in the
invariant native polarization. -/
def occupiedTwoChiAmplitudes (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ) :
    Fin 3 → PeriodicCubicSite L → ℂ
  | 0 => fun i =>
      clockAmplitude 1 h (twoChiPsiRate 1 (0 + 361) 0
        (axisStencilRate (2 * axisAngle L))) n * axisWave L i
  | 1 => fun _ => 0
  | _ => fun i =>
      clockAmplitude 361 h (twoChiReferenceRate 1 (0 + 361)
        (axisStencilRate (axisAngle L))) n * star (axisWave L i)

theorem occupied_two_chi_wave_is_polarized
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ) :
    periodicTwoChi L 1 0 361 h n =
      stateOfLayer (polarizedLayer
        (occupiedTwoChiAmplitudes L h n 0)
        (occupiedTwoChiAmplitudes L h n 1)
        (occupiedTwoChiAmplitudes L h n 2)) := by
  apply congrArg stateOfLayer
  funext site
  apply Prod.ext <;> funext c <;> fin_cases c <;>
    simp [twoChiLayer,
      occupiedTwoChiAmplitudes, polarizedLayer,
      clockAmplitude]

def amplitudeLine {Site : Type} (base direction : Site → ℂ)
    (eps : ℝ) (site : Site) : ℂ :=
  base site + eps • direction site

theorem amplitude_line_hasDerivAt {Site : Type}
    (base direction : Site → ℂ) (site : Site) :
    HasDerivAt (fun eps : ℝ => amplitudeLine base direction eps site)
      (direction site) 0 := by
  simpa [amplitudeLine] using
    ((hasDerivAt_id (0 : ℝ)).smul_const (direction site)).const_add (base site)

/-- The exact occupied wave lies in the sector to which the pinned
`polarized_native_step_derivative` applies. That sector fixes the second
matter polarization to zero, so this is a spatial Ψ–χ tangent, not yet a
four-component Dirac readout. -/
theorem occupied_wave_second_polarization_zero
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (site : PeriodicCubicSite L) :
    (periodicTwoChi L 1 0 361 h n).psi site 1 = 0 := by
  rw [occupied_two_chi_wave_is_polarized]
  rfl

/-- The nonuniform exact reference is matter-occupied at every site and
layer whenever the native centered phase is admissible. -/
theorem occupied_two_chi_wave_matter_density
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (site : PeriodicCubicSite L)
    (ht : 0 ≤ centeredPhaseRateSq h
      (twoChiPsiRate 1 (0 + 361) 0
        (axisStencilRate (2 * axisAngle L)))) :
    density ((periodicTwoChi L 1 0 361 h n).psi site) = 1 := by
  have hc : Complex.normSq (clockAmplitude 1 h
      (twoChiPsiRate 1 (0 + 361) 0
        (axisStencilRate (2 * axisAngle L))) n * axisWave L site) = 1 := by
    rw [Complex.normSq_mul, clock_norm _ _ _ _ ht, axisWave_norm]
    norm_num [Complex.normSq]
  simpa [periodicTwoChi, twoChiHistory, twoChiLayer, stateOfLayer,
    density, Fin.sum_univ_three] using hc

/-- The native free-Dirac zero-mode test direction used by the occupied
mixing audit is outside this particular invariant polarization. -/
theorem second_dirac_mode_outside_occupied_wave_polarization
    (L : ℕ) [NeZero L] (site : PeriodicCubicSite L)
    (a b c : PeriodicCubicSite L → ℂ) :
    (periodicNativeTangentState (periodicC19ZeroMode L)
      secondDiracModePosition).psi ≠
      (stateOfLayer (polarizedLayer a b c)).psi := by
  intro heq
  have hsite := congrFun heq site
  have hcomponent := congrFun hsite (1 : Fin 3)
  rw [second_dirac_zero_mode_is_clock_probe] at hcomponent
  norm_num [occupiedClockMatter, stateOfLayer, polarizedLayer] at hcomponent

end
end LeanWeakForce
