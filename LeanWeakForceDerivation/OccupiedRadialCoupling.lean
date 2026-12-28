import LeanWeakForceDerivation.OccupiedChannelBlocks

/-! The occupied carrier's reciprocal regulator response, contrasted
with the χ-free tangent of the empty matter polarization. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site : Type}

def radialMatterDirection (a : Site → ℂ) : VectorLayer Site :=
  fun i => (![a i, 0, 0], ![0, 0, 0])

theorem radial_onsite_chi_source (a c : Site → ℂ) (i : Site) :
    (fullLocalTangent (occupiedAxisLayer a c i)
      (radialMatterDirection a i)).2 2 =
      -(((2 * Complex.normSq (a i) : ℝ) : ℂ) * c i) := by
  simp [fullLocalTangent, occupiedAxisLayer,
    radialMatterDirection, c3RealPair, Fin.sum_univ_three,
    Complex.mul_conj, density]

/-- Turning up the occupied matter polarization by its own profile
turns up the same wedge channel that is already present in the reference. -/
theorem radial_channel_tangent_shape (a c : Site → ℂ) (i : Site) :
    fullChannelTangent (occupiedAxisLayer a c)
      (radialMatterDirection a) i =
    (![0, -(c i * a i), 0], ![0, 0, 0]) := by
  apply Prod.ext <;> funext k <;> fin_cases k <;>
    simp [fullChannelTangent, occupiedAxisLayer,
      radialMatterDirection, wedgeFirstVariation,
      wedge, c3Add, stateOfLayer]

theorem occupied_axis_stencil_exact (g : C19Lattice Site)
    (a c : Site → ℂ) (i : Site) :
    vectorStencil g (channels ∘ occupiedAxisLayer a c) i =
    (![0, -spectralRulerForce g (c*a) i, 0],
     ![0, 0, spectralRulerForce g c i]) := by
  have heq : occupiedAxisLayer a c = planarMatterLayer a (fun _ => 0) c := by
    funext j
    apply Prod.ext <;> funext k <;> fin_cases k <;>
      simp [occupiedAxisLayer, planarMatterLayer]
  rw [heq, planar_stencil]
  simp [spectralRulerForce]

theorem radial_stencil_shape (g : C19Lattice Site)
    (a c : Site → ℂ) (i : Site) :
    vectorStencil g (fullChannelTangent (occupiedAxisLayer a c)
      (radialMatterDirection a)) i =
    (![0, -spectralRulerForce g (c*a) i, 0], ![0, 0, 0]) := by
  apply Prod.ext
  · funext j
    let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.fst ℝ C3 C3)
    change eval (vectorStencil g
      (fullChannelTangent (occupiedAxisLayer a c)
        (radialMatterDirection a)) i) = _
    fin_cases j <;>
      simp [vectorStencil, map_sum, eval, radial_channel_tangent_shape,
        spectralRulerForce, Complex.real_smul,
        ← Finset.sum_neg_distrib, Pi.mul_apply]
    apply Finset.sum_congr rfl
    intro n _
    ring
  · funext j
    let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.snd ℝ C3 C3)
    change eval (vectorStencil g
      (fullChannelTangent (occupiedAxisLayer a c)
        (radialMatterDirection a)) i) = _
    fin_cases j <;>
      simp [vectorStencil, map_sum, eval, radial_channel_tangent_shape,
        Complex.real_smul]

/-- The complete native reciprocal χ response to a radial matter change.
The spatial area correction is retained explicitly. -/
theorem radial_full_chi_source (g : C19Lattice Site)
    (a c : Site → ℂ) (i : Site) :
    (fullForceTangent g (occupiedAxisLayer a c)
      (radialMatterDirection a) i).2 2 =
      -(((2 * Complex.normSq (a i) : ℝ) : ℂ) * c i) +
      2 * star (a i) * spectralRulerForce g (c*a) i / 361 := by
  simp [fullForceTangent, occupied_axis_stencil_exact,
    radial_stencil_shape,
    fullTransportTangent, radialMatterDirection, occupiedAxisLayer,
    fullLocalTangent, c3RealPair,
    Fin.sum_univ_three, density, Complex.mul_conj]
  simp [Matrix.vecHead, Matrix.vecTail, c3ScaleReal,
    wedgeAdjoint]
  ring

/-- The occupied carrier's wedge product has no spatial variation: its
matter and regulator phases run in opposite directions. -/
theorem occupied_axis_product_constant
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ) :
    (occupiedTwoChiAmplitudes L h n 2 *
      occupiedTwoChiAmplitudes L h n 0) =
    fun _ =>
      clockAmplitude 361 h (twoChiReferenceRate 1 (0 + 361)
        (axisStencilRate (axisAngle L))) n *
      clockAmplitude 1 h (twoChiPsiRate 1 (0 + 361) 0
        (axisStencilRate (2 * axisAngle L))) n := by
  funext i
  simp only [Pi.mul_apply, occupiedTwoChiAmplitudes]
  calc
    clockAmplitude 361 h (twoChiReferenceRate 1 (0 + 361)
          (axisStencilRate (axisAngle L))) n * star (axisWave L i) *
        (clockAmplitude 1 h (twoChiPsiRate 1 (0 + 361) 0
          (axisStencilRate (2 * axisAngle L))) n * axisWave L i) =
      (clockAmplitude 361 h (twoChiReferenceRate 1 (0 + 361)
          (axisStencilRate (axisAngle L))) n *
        clockAmplitude 1 h (twoChiPsiRate 1 (0 + 361) 0
          (axisStencilRate (2 * axisAngle L))) n) *
        (axisWave L i * star (axisWave L i)) := by ring
    _ = _ := by
      have hw : axisWave L i * star (axisWave L i) = 1 := by
        simpa [axisWave_norm L i] using Complex.mul_conj (axisWave L i)
      rw [hw]
      ring

/-- On the exact Ψ-occupied, freely evolving reference, the spatial
correction vanishes and the reciprocal radial χ source remains. -/
theorem occupied_wave_radial_chi_source
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (i : PeriodicCubicSite L) :
    (fullForceTangent (periodicC19Geometry L)
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (radialMatterDirection (occupiedTwoChiAmplitudes L h n 0)) i).2 2 =
    -(((2 * Complex.normSq
      (occupiedTwoChiAmplitudes L h n 0 i) : ℝ) : ℂ) *
      occupiedTwoChiAmplitudes L h n 2 i) := by
  rw [occupied_wave_axis_layer, radial_full_chi_source]
  rw [occupied_axis_product_constant]
  simp [spectralRulerForce]

/-- On the admissible matter clock the occupied density is exactly one,
so the full reciprocal radial response has the explicit coefficient two. -/
theorem occupied_wave_radial_chi_source_unit
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (i : PeriodicCubicSite L)
    (ht : 0 ≤ centeredPhaseRateSq h
      (twoChiPsiRate 1 (0 + 361) 0
        (axisStencilRate (2 * axisAngle L)))) :
    (fullForceTangent (periodicC19Geometry L)
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (radialMatterDirection (occupiedTwoChiAmplitudes L h n 0)) i).2 2 =
    -2 * occupiedTwoChiAmplitudes L h n 2 i := by
  rw [occupied_wave_radial_chi_source]
  have ha : Complex.normSq (occupiedTwoChiAmplitudes L h n 0 i) = 1 := by
    change Complex.normSq (clockAmplitude 1 h
      (twoChiPsiRate 1 (0 + 361) 0
        (axisStencilRate (2 * axisAngle L))) n * axisWave L i) = 1
    rw [Complex.normSq_mul, clock_norm _ _ _ _ ht, axisWave_norm]
    norm_num [Complex.normSq]
  rw [ha]
  norm_num

/-- With an admitted nonzero regulator amplitude, that full occupied
radial response cannot vanish. -/
theorem occupied_wave_radial_chi_source_ne_zero
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (i : PeriodicCubicSite L)
    (htPsi : 0 ≤ centeredPhaseRateSq h
      (twoChiPsiRate 1 (0 + 361) 0
        (axisStencilRate (2 * axisAngle L))))
    (htChi : 0 ≤ centeredPhaseRateSq h
      (twoChiReferenceRate 1 (0 + 361)
        (axisStencilRate (axisAngle L)))) :
    (fullForceTangent (periodicC19Geometry L)
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (radialMatterDirection (occupiedTwoChiAmplitudes L h n 0)) i).2 2 ≠ 0 := by
  rw [occupied_wave_radial_chi_source_unit L h n i htPsi]
  have hc : Complex.normSq (occupiedTwoChiAmplitudes L h n 2 i) = 361 := by
    change Complex.normSq (clockAmplitude 361 h
      (twoChiReferenceRate 1 (0 + 361)
        (axisStencilRate (axisAngle L))) n * star (axisWave L i)) = 361
    rw [Complex.normSq_mul, clock_norm _ _ _ _ htChi]
    simp [axisWave_norm]
  intro hz
  have hzero : occupiedTwoChiAmplitudes L h n 2 i = 0 := by
    apply (mul_eq_zero.mp hz).resolve_left
    norm_num
  rw [hzero] at hc
  norm_num [Complex.normSq] at hc

end
end LeanWeakForce
