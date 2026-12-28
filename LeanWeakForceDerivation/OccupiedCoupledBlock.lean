import LeanWeakForceDerivation.OccupiedOrbitTangent

/-! The real radial subblock of the exact occupied native force. It is a
necessary coupled tangent calculation, not a four-component Dirac readout. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

def uniformRadialLayer (L : ℕ) [NeZero L] (p r : ℝ) :
    State (PeriodicCubicSite L) :=
  stateOfLayer (calibrationLayer (fun _ => 1) (p : ℂ) 0 (r : ℂ))

def uniformMatterForce (p r : ℝ) : ℝ := -((p ^ 2 + r ^ 2) * p)

def uniformChiForce (p r : ℝ) : ℝ :=
  -((p ^ 2 + calibrationWell (r ^ 2)) * r)

theorem uniform_radial_force_block
    (L : ℕ) [NeZero L] (p r : ℝ)
    (site : PeriodicCubicSite L) :
    (vectorForce (periodicC19Geometry L)
      (vectorLayer (uniformRadialLayer L p r)) site).1 1 =
        (uniformMatterForce p r : ℂ) ∧
    (vectorForce (periodicC19Geometry L)
      (vectorLayer (uniformRadialLayer L p r)) site).2 0 =
        (uniformChiForce p r : ℂ) := by
  have hu : ∀ i : PeriodicCubicSite L,
      Complex.normSq ((fun _ => (1 : ℂ)) i) = 1 := by
    intro i
    norm_num [Complex.normSq]
  have hs : ∀ i : PeriodicCubicSite L,
      spectralRulerForce (periodicC19Geometry L) (fun _ => 1) i =
        -(0 : ℂ) * (fun _ => 1) i := by
    intro i
    simp [spectralRulerForce]
  rw [uniformRadialLayer, vectorLayer_stateOfLayer,
    calibration_vector_force (periodicC19Geometry L) (fun _ => 1)
      0 hu hs (p : ℂ) 0 (r : ℂ)]
  constructor
  · simp [calibrationLayer, clockRate, uniformMatterForce,
      Complex.normSq, Complex.real_smul]
    ring
  · simp [calibrationLayer, calibrationChiRate, uniformChiForce,
      Complex.normSq, Complex.real_smul]
    ring_nf

/-- Exact matter and regulator force changes for the two independent radial
amplitude directions at the first layer of the occupied native orbit. -/
theorem uniform_matter_force_matter_increment (eps : ℝ) :
    uniformMatterForce (1 + eps) 19 - uniformMatterForce 1 19 =
      -364 * eps - 3 * eps ^ 2 - eps ^ 3 := by
  unfold uniformMatterForce
  ring

theorem uniform_matter_force_chi_increment (eps : ℝ) :
    uniformMatterForce 1 (19 + eps) - uniformMatterForce 1 19 =
      -38 * eps - eps ^ 2 := by
  unfold uniformMatterForce
  ring

theorem uniform_chi_force_matter_increment (eps : ℝ) :
    uniformChiForce (1 + eps) 19 - uniformChiForce 1 19 =
      -38 * eps - 19 * eps ^ 2 := by
  norm_num [uniformChiForce, calibrationWell]
  ring

theorem uniform_chi_force_chi_increment (eps : ℝ) :
    uniformChiForce 1 (19 + eps) - uniformChiForce 1 19 =
      -eps - (3 / 19 ^ 8 : ℝ) * (eps ^ 2 + 38 * eps) ^ 5 * (19 + eps) := by
  norm_num [uniformChiForce, calibrationWell]
  ring

end
end LeanWeakForce
