import LeanWeakForceDerivation.FrozenSurroundings

/-! First variation of a spatially localized matter packet on an exact
occupied Ψ–χ background, using the full C19 native force. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site : Type}

def carrierMatterDirection (u : Site → ℂ) : VectorLayer Site :=
  fun i => (![u i, 0, 0], ![0, 0, 0])

theorem carrier_channel_tangent_shape
    (a c u : Site → ℂ) (i : Site) :
    fullChannelTangent (occupiedAxisLayer a c)
      (carrierMatterDirection u) i =
    (![0, -(c i * u i), 0], ![0, 0, 0]) := by
  apply Prod.ext <;> funext k <;> fin_cases k <;>
    simp [fullChannelTangent, occupiedAxisLayer,
      carrierMatterDirection, wedgeFirstVariation,
      wedge, c3Add, stateOfLayer]

theorem carrier_stencil_shape (g : C19Lattice Site)
    (a c u : Site → ℂ) (i : Site) :
    vectorStencil g (fullChannelTangent (occupiedAxisLayer a c)
      (carrierMatterDirection u)) i =
    (![0, -spectralRulerForce g (c*u) i, 0], ![0, 0, 0]) := by
  apply Prod.ext
  · funext j
    let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.fst ℝ C3 C3)
    change eval (vectorStencil g
      (fullChannelTangent (occupiedAxisLayer a c)
        (carrierMatterDirection u)) i) = _
    fin_cases j <;>
      simp [vectorStencil, map_sum, eval, carrier_channel_tangent_shape,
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
        (carrierMatterDirection u)) i) = _
    fin_cases j <;>
      simp [vectorStencil, map_sum, eval, carrier_channel_tangent_shape,
        Complex.real_smul]

/-- The exact regulator-force tangent of an arbitrary matter packet.
The first term is the local density response; the other two terms are the
full reciprocal area response, including neighbor variations. -/
theorem carrier_full_chi_source (g : C19Lattice Site)
    (a c u : Site → ℂ) (i : Site) :
    (fullForceTangent g (occupiedAxisLayer a c)
      (carrierMatterDirection u) i).2 2 =
      -(((2 * c3RealPair ![a i, 0, 0] ![u i, 0, 0] : ℝ) : ℂ) * c i) +
      (star (u i) * spectralRulerForce g (c*a) i +
        star (a i) * spectralRulerForce g (c*u) i) / 361 := by
  simp [fullForceTangent, occupied_axis_stencil_exact,
    carrier_stencil_shape, fullTransportTangent,
    carrierMatterDirection, occupiedAxisLayer,
    fullLocalTangent, c3RealPair, Fin.sum_univ_three,
    density]
  simp [Matrix.vecHead, Matrix.vecTail, c3ScaleReal, wedgeAdjoint]
  ring

/-- The complete first-order χ response of an arbitrary matter packet on
the same freely evolving occupied wave used for the chiral test. -/
theorem occupied_wave_packet_chi_source
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (u : PeriodicCubicSite L → ℂ) (i : PeriodicCubicSite L) :
    (fullForceTangent (periodicC19Geometry L)
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (carrierMatterDirection u) i).2 2 =
      -(((2 * c3RealPair
        ![occupiedTwoChiAmplitudes L h n 0 i, 0, 0]
        ![u i, 0, 0] : ℝ) : ℂ) *
        occupiedTwoChiAmplitudes L h n 2 i) +
      star (occupiedTwoChiAmplitudes L h n 0 i) *
        spectralRulerForce (periodicC19Geometry L)
          (occupiedTwoChiAmplitudes L h n 2 * u) i / 361 := by
  rw [occupied_wave_axis_layer, carrier_full_chi_source,
    occupied_axis_product_constant]
  simp [spectralRulerForce]

/-- If both committed perturbation layers contain only a matter packet,
the full native tangent creates this χ response on the next layer.
No χ displacement is inserted by hand. -/
theorem occupied_wave_packet_next_chi
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (u₀ u : PeriodicCubicSite L → ℂ)
    (i : PeriodicCubicSite L) :
    (fullStepTangent (periodicC19Geometry L) h
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (carrierMatterDirection u₀)
      (carrierMatterDirection u) i).2 2 =
      (h : ℂ) ^ 2 *
        ((fullForceTangent (periodicC19Geometry L)
          (vectorLayer (periodicTwoChi L 1 0 361 h n))
          (carrierMatterDirection u) i).2 2) := by
  simp [fullStepTangent, scalarCenteredStep,
    carrierMatterDirection]

/-- At a site where the launched matter packet is absent, the occupied
carrier still transmits the packet's C19 area gradient into χ. -/
theorem carrier_exterior_chi_source (g : C19Lattice Site)
    (a c u : Site → ℂ) (i : Site) (hu : u i = 0) :
    (fullForceTangent g (occupiedAxisLayer a c)
      (carrierMatterDirection u) i).2 2 =
      star (a i) * spectralRulerForce g (c*u) i / 361 := by
  rw [carrier_full_chi_source]
  simp [hu, c3RealPair, Fin.sum_univ_three]

theorem carrier_exterior_chi_source_ne_zero (g : C19Lattice Site)
    (a c u : Site → ℂ) (i : Site) (hu : u i = 0)
    (ha : a i ≠ 0)
    (hgradient : spectralRulerForce g (c*u) i ≠ 0) :
    (fullForceTangent g (occupiedAxisLayer a c)
      (carrierMatterDirection u) i).2 2 ≠ 0 := by
  rw [carrier_exterior_chi_source g a c u i hu]
  simp [ha, hgradient]

/-- On the exact freely evolving Ψ-occupied wave, no extra assumption that
the background matter amplitude is nonzero is needed: its density is one. -/
theorem occupied_wave_packet_exterior_chi_ne_zero
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (u : PeriodicCubicSite L → ℂ) (i : PeriodicCubicSite L)
    (hu : u i = 0)
    (ht : 0 ≤ centeredPhaseRateSq h
      (twoChiPsiRate 1 (0 + 361) 0
        (axisStencilRate (2 * axisAngle L))))
    (hgradient : spectralRulerForce (periodicC19Geometry L)
      (occupiedTwoChiAmplitudes L h n 2 * u) i ≠ 0) :
    (fullForceTangent (periodicC19Geometry L)
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (carrierMatterDirection u) i).2 2 ≠ 0 := by
  rw [occupied_wave_axis_layer]
  have ha : occupiedTwoChiAmplitudes L h n 0 i ≠ 0 := by
    intro hz
    have hnorm : Complex.normSq
        (occupiedTwoChiAmplitudes L h n 0 i) = 1 := by
      change Complex.normSq (clockAmplitude 1 h
        (twoChiPsiRate 1 (0 + 361) 0
          (axisStencilRate (2 * axisAngle L))) n * axisWave L i) = 1
      rw [Complex.normSq_mul, clock_norm _ _ _ _ ht, axisWave_norm]
      norm_num [Complex.normSq]
    rw [hz] at hnorm
    norm_num [Complex.normSq] at hnorm
  exact carrier_exterior_chi_source_ne_zero
    (periodicC19Geometry L)
    (occupiedTwoChiAmplitudes L h n 0)
    (occupiedTwoChiAmplitudes L h n 2) u i hu ha hgradient

/-- A packet confined to Ψ on both input layers acquires χ outside its
matter support at the very next tangent layer whenever its C19 gradient
there is nonzero. This is a sharp-cutoff obstruction, not a no-go for a
smooth Ψ–χ dressed localized mode. -/
theorem occupied_wave_packet_next_exterior_chi_ne_zero
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (u₀ u : PeriodicCubicSite L → ℂ) (i : PeriodicCubicSite L)
    (hh : h ≠ 0) (hu : u i = 0)
    (ht : 0 ≤ centeredPhaseRateSq h
      (twoChiPsiRate 1 (0 + 361) 0
        (axisStencilRate (2 * axisAngle L))))
    (hgradient : spectralRulerForce (periodicC19Geometry L)
      (occupiedTwoChiAmplitudes L h n 2 * u) i ≠ 0) :
    (fullStepTangent (periodicC19Geometry L) h
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (carrierMatterDirection u₀)
      (carrierMatterDirection u) i).2 2 ≠ 0 := by
  rw [occupied_wave_packet_next_chi]
  exact mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast hh))
    (occupied_wave_packet_exterior_chi_ne_zero L h n u i hu ht hgradient)


end
end LeanWeakForce
