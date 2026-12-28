import LeanWeakForceDerivation.OccupiedPacketTangent

/-! The coupled action-derived tangent for a candidate dressed mode on an
occupied Ψ–χ background. No localized eigenmode is assumed. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site : Type}

def occupiedDressedDirection (u v : Site → ℂ) : VectorLayer Site :=
  fun i => (![u i, 0, 0], ![0, 0, v i])

theorem occupied_dressed_channel_shape (a c u v : Site → ℂ)
    (i : Site) :
    fullChannelTangent (occupiedAxisLayer a c)
      (occupiedDressedDirection u v) i =
    (![0, -(v i * a i + c i * u i), 0], ![0, 0, v i]) := by
  apply Prod.ext <;> funext k <;> fin_cases k <;>
    simp [fullChannelTangent, occupiedAxisLayer,
      occupiedDressedDirection, wedgeFirstVariation,
      wedge, c3Add, stateOfLayer] <;> ring

theorem occupied_dressed_stencil_shape (g : C19Lattice Site)
    (a c u v : Site → ℂ) (i : Site) :
    vectorStencil g (fullChannelTangent (occupiedAxisLayer a c)
      (occupiedDressedDirection u v)) i =
    (![0, -spectralRulerForce g (v*a+c*u) i, 0],
     ![0, 0, spectralRulerForce g v i]) := by
  apply Prod.ext
  · funext j
    let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.fst ℝ C3 C3)
    change eval (vectorStencil g
      (fullChannelTangent (occupiedAxisLayer a c)
        (occupiedDressedDirection u v)) i) = _
    fin_cases j <;>
      simp [vectorStencil, map_sum, eval,
        occupied_dressed_channel_shape,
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
        (occupiedDressedDirection u v)) i) = _
    fin_cases j <;>
      simp [vectorStencil, map_sum, eval,
        occupied_dressed_channel_shape,
        spectralRulerForce, Complex.real_smul]

/-- Exact coupled matter tangent in the occupied axis sector. -/
theorem occupied_dressed_matter_force (g : C19Lattice Site)
    (a c u v : Site → ℂ) (i : Site) :
    (fullForceTangent g (occupiedAxisLayer a c)
      (occupiedDressedDirection u v) i).1 0 =
      -(((2 * c3RealPair ![0, 0, c i] ![0, 0, v i] +
          2 * c3RealPair ![a i, 0, 0] ![u i, 0, 0] : ℝ) : ℂ) * a i) -
      (((Complex.normSq (c i) + Complex.normSq (a i) : ℝ) : ℂ) * u i) +
      (star (v i) * spectralRulerForce g (c*a) i +
        star (c i) * spectralRulerForce g (v*a+c*u) i) / 361 := by
  simp [fullForceTangent, occupied_axis_stencil_exact,
    occupied_dressed_stencil_shape, fullTransportTangent,
    occupiedDressedDirection, occupiedAxisLayer,
    fullLocalTangent, c3RealPair, Fin.sum_univ_three,
    density]
  simp [Matrix.vecHead, Matrix.vecTail, c3ScaleReal, wedgeAdjoint]
  ring

/-- Exact reciprocal χ tangent of the same dressed perturbation.
The χ spring, local loading, and both area variations are all retained. -/
theorem occupied_dressed_chi_force (g : C19Lattice Site)
    (a c u v : Site → ℂ) (i : Site) :
    (fullForceTangent g (occupiedAxisLayer a c)
      (occupiedDressedDirection u v) i).2 2 =
      -(((2 * c3RealPair ![a i, 0, 0] ![u i, 0, 0] +
          wellSlope (Complex.normSq (c i)) *
            (2 * c3RealPair ![0, 0, c i] ![0, 0, v i]) : ℝ) : ℂ) * c i) -
      (((Complex.normSq (a i) +
          calibrationWell (Complex.normSq (c i)) : ℝ) : ℂ) * v i) +
      spectralRulerForce g v i +
      (star (u i) * spectralRulerForce g (c*a) i +
        star (a i) * spectralRulerForce g (v*a+c*u) i) / 361 := by
  simp [fullForceTangent, occupied_axis_stencil_exact,
    occupied_dressed_stencil_shape, fullTransportTangent,
    occupiedDressedDirection, occupiedAxisLayer,
    fullLocalTangent, c3RealPair, Fin.sum_univ_three,
    density]
  simp [Matrix.vecHead, Matrix.vecTail, c3ScaleReal, wedgeAdjoint]
  ring

/-- On the exact freely evolving occupied wave, the background wedge is
spatially constant. These are the two coupled force equations that a
localized linear mode would have to solve at this time layer. -/
theorem occupied_wave_dressed_matter_force
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (u v : PeriodicCubicSite L → ℂ) (i : PeriodicCubicSite L) :
    let a := occupiedTwoChiAmplitudes L h n 0
    let c := occupiedTwoChiAmplitudes L h n 2
    (fullForceTangent (periodicC19Geometry L)
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (occupiedDressedDirection u v) i).1 0 =
      -(((2 * c3RealPair ![0, 0, c i] ![0, 0, v i] +
          2 * c3RealPair ![a i, 0, 0] ![u i, 0, 0] : ℝ) : ℂ) * a i) -
      (((Complex.normSq (c i) + Complex.normSq (a i) : ℝ) : ℂ) * u i) +
      star (c i) * spectralRulerForce (periodicC19Geometry L)
        (v*a+c*u) i / 361 := by
  dsimp only
  rw [occupied_wave_axis_layer, occupied_dressed_matter_force,
    occupied_axis_product_constant]
  simp [spectralRulerForce]

theorem occupied_wave_dressed_chi_force
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (u v : PeriodicCubicSite L → ℂ) (i : PeriodicCubicSite L) :
    let a := occupiedTwoChiAmplitudes L h n 0
    let c := occupiedTwoChiAmplitudes L h n 2
    (fullForceTangent (periodicC19Geometry L)
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (occupiedDressedDirection u v) i).2 2 =
      -(((2 * c3RealPair ![a i, 0, 0] ![u i, 0, 0] +
          wellSlope (Complex.normSq (c i)) *
            (2 * c3RealPair ![0, 0, c i] ![0, 0, v i]) : ℝ) : ℂ) * c i) -
      (((Complex.normSq (a i) +
          calibrationWell (Complex.normSq (c i)) : ℝ) : ℂ) * v i) +
      spectralRulerForce (periodicC19Geometry L) v i +
      star (a i) * spectralRulerForce (periodicC19Geometry L)
        (v*a+c*u) i / 361 := by
  dsimp only
  rw [occupied_wave_axis_layer, occupied_dressed_chi_force,
    occupied_axis_product_constant]
  simp [spectralRulerForce]

end
end LeanWeakForce
