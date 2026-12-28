import LeanWeakForceDerivation.OccupiedFlavorPhase
import LeanWeakForceDerivation.OccupiedCheckerboardBlocks

/-! Exact channel mixing from a spatially varying internal χ tilt.
This is a native force identity, not a chiral weak-current identification. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site : Type}

def tiltedMatterLayer (a c d : Site → ℂ) : VectorLayer Site :=
  fun i => (![a i, 0, 0], ![c i, d i, 0])

/-- The tilted χ direction creates an area channel proportional to d*a. -/
theorem tilted_stencil (g : C19Lattice Site)
    (a c d : Site → ℂ) (i : Site) :
    vectorStencil g (channels ∘ tiltedMatterLayer a c d) i =
      (![-spectralRulerForce g (d*a) i, 0, 0],
       ![spectralRulerForce g c i, spectralRulerForce g d i, 0]) := by
  apply Prod.ext
  · funext j
    let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.fst ℝ C3 C3)
    change eval (vectorStencil g (channels ∘ tiltedMatterLayer a c d) i) = _
    fin_cases j <;>
      simp [vectorStencil, map_sum, eval, tiltedMatterLayer,
        channels, wedge, spectralRulerForce, Complex.real_smul,
        ← Finset.sum_neg_distrib, Pi.mul_apply]
    apply Finset.sum_congr rfl
    intro n _
    ring
  · funext j
    let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.snd ℝ C3 C3)
    change eval (vectorStencil g (channels ∘ tiltedMatterLayer a c d) i) = _
    fin_cases j <;>
      simp [vectorStencil, map_sum, eval, tiltedMatterLayer,
        channels, spectralRulerForce, Complex.real_smul]

/-- The complete action-derived Ψ force creates an initially empty second
matter component precisely through the nonuniform wedge d*a. -/
theorem tilted_second_matter_force (g : C19Lattice Site)
    (a c d : Site → ℂ) (i : Site) :
    (vectorForce g (tiltedMatterLayer a c d) i).1 1 =
      -(star (c i) * spectralRulerForce g (d*a) i) / 361 := by
  unfold vectorForce
  rw [tilted_stencil]
  simp [localForce, onsiteGradient, density, stateOfLayer,
    tiltedMatterLayer, transportResponse, wedgeAdjoint,
    c3ScaleReal, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
  ring

/-- If the second matter component is absent in both committed layers,
its next value is precisely the C19 wedge-gradient source. The χ field
remains in the native update rather than being held fixed. -/
theorem tilted_second_matter_next [Fintype Site]
    (g : C19Lattice Site) (h : ℝ)
    (a₀ c₀ d₀ a c d : Site → ℂ) (i : Site) :
    (vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (tiltedMatterLayer a₀ c₀ d₀))
      (stateOfLayer (tiltedMatterLayer a c d))) i).1 1 =
      (h : ℂ)^2 *
        (-(star (c i) * spectralRulerForce g (d*a) i) / 361) := by
  rw [native_vector_step, vectorLayer_stateOfLayer,
    vectorLayer_stateOfLayer]
  simp [tiltedMatterLayer, tilted_second_matter_force,
    Complex.real_smul, two_mul, Pi.add_apply, Pi.sub_apply]

/-- Thus a nonzero tilt, nonzero C19 wedge gradient, and nonzero timestep
give an actual next-layer channel transfer in the unchanged action. -/
theorem tilted_second_matter_next_ne_zero [Fintype Site]
    (g : C19Lattice Site) (h : ℝ)
    (a₀ c₀ d₀ a c d : Site → ℂ) (i : Site)
    (hh : h ≠ 0) (hc : c i ≠ 0)
    (hgradient : spectralRulerForce g (d*a) i ≠ 0) :
    (vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (tiltedMatterLayer a₀ c₀ d₀))
      (stateOfLayer (tiltedMatterLayer a c d))) i).1 1 ≠ 0 := by
  rw [tilted_second_matter_next]
  apply mul_ne_zero
  · exact pow_ne_zero 2 (by exact_mod_cast hh)
  · apply div_ne_zero
    · exact neg_ne_zero.mpr (mul_ne_zero (star_ne_zero.mpr hc) hgradient)
    · norm_num

/-- A finite periodic C19 checkerboard supplies an explicit nonzero
spatial wedge gradient. This is a force witness, not a freely evolving
occupied background or weak-current state. -/
theorem tilted_checkerboard_channel_created
    (i : PeriodicCubicSite 2) :
    (vectorLayer (LeanGauge.advance (1 / 19)
      (c19Bond (periodicC19Geometry 2))
      (stateOfLayer (tiltedMatterLayer
        (fun _ => 1) (fun _ => 19)
        (periodicC19QuantizedMode 2 ![(1 : ZMod 2), 1, 1]).character))
      (stateOfLayer (tiltedMatterLayer
        (fun _ => 1) (fun _ => 19)
        (periodicC19QuantizedMode 2 ![(1 : ZMod 2), 1, 1]).character))) i).1 1 ≠ 0 := by
  let mode := periodicC19QuantizedMode 2 ![(1 : ZMod 2), 1, 1]
  have hcharacter : mode.character i ≠ 0 := by
    intro hzero
    have hnorm := mode.normSq_one i
    simp [hzero] at hnorm
  have hgradient : spectralRulerForce (periodicC19Geometry 2)
      (mode.character * (fun _ => 1)) i ≠ 0 := by
    have hprod : mode.character * (fun _ : PeriodicCubicSite 2 => (1 : ℂ)) =
        mode.character := by
      funext j
      simp [Pi.mul_apply]
    rw [hprod, show mode.character =
      (periodicC19QuantizedMode 2 ![(1 : ZMod 2), 1, 1]).character from rfl,
      three_axis_checkerboard_native_force]
    simpa [Complex.real_smul] using
      (mul_ne_zero (by norm_num : ((-48 : ℝ) : ℂ) ≠ 0) hcharacter)
  exact tilted_second_matter_next_ne_zero (periodicC19Geometry 2)
    (1 / 19) (fun _ => 1) (fun _ => 19) mode.character
    (fun _ => 1) (fun _ => 19) mode.character i
    (by norm_num) (by norm_num) hgradient

end
end LeanWeakForce
