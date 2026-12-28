import LeanWeakForceDerivation.OccupiedDressedTangent

/-! Necessary exterior matching condition for a coupled occupied Ψ–χ mode.
The background remains the freely evolving occupied wave; no exterior site
is held fixed. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site : Type}

/-- At a site where both dressed fields vanish, the only first-order χ
force is the sum of the native χ spring and reciprocal area transport. -/
theorem dressed_exterior_chi_force (g : C19Lattice Site)
    (a c u v : Site → ℂ) (i : Site)
    (hu : u i = 0) (hv : v i = 0) :
    (fullForceTangent g (occupiedAxisLayer a c)
      (occupiedDressedDirection u v) i).2 2 =
      spectralRulerForce g v i +
      star (a i) * spectralRulerForce g (v*a+c*u) i / 361 := by
  rw [occupied_dressed_chi_force]
  simp [hu, hv, c3RealPair, Fin.sum_univ_three]

/-- If the previous and current layers both vanish at an exterior site,
the next χ displacement is exactly the coupled neighbor imbalance. -/
theorem dressed_exterior_next_chi (g : C19Lattice Site) (h : ℝ)
    (a c u₀ v₀ u v : Site → ℂ) (i : Site)
    (_hu₀ : u₀ i = 0) (hv₀ : v₀ i = 0)
    (hu : u i = 0) (hv : v i = 0) :
    (fullStepTangent g h (occupiedAxisLayer a c)
      (occupiedDressedDirection u₀ v₀)
      (occupiedDressedDirection u v) i).2 2 =
      (h : ℂ) ^ 2 *
        (spectralRulerForce g v i +
          star (a i) * spectralRulerForce g (v*a+c*u) i / 361) := by
  rw [show (fullStepTangent g h (occupiedAxisLayer a c)
      (occupiedDressedDirection u₀ v₀)
      (occupiedDressedDirection u v) i).2 2 =
      (h : ℂ) ^ 2 *
        (fullForceTangent g (occupiedAxisLayer a c)
          (occupiedDressedDirection u v) i).2 2 by
        simp [fullStepTangent, scalarCenteredStep,
          occupiedDressedDirection, hv₀, hv]]
  rw [dressed_exterior_chi_force g a c u v i hu hv]

/-- A sharp exterior can remain empty for the next native tangent update
only when the χ spring and reciprocal area term cancel exactly. -/
theorem dressed_exterior_balance_iff (g : C19Lattice Site) (h : ℝ)
    (a c u₀ v₀ u v : Site → ℂ) (i : Site)
    (hh : h ≠ 0) (hu₀ : u₀ i = 0) (hv₀ : v₀ i = 0)
    (hu : u i = 0) (hv : v i = 0) :
    (fullStepTangent g h (occupiedAxisLayer a c)
      (occupiedDressedDirection u₀ v₀)
      (occupiedDressedDirection u v) i).2 2 = 0 ↔
      spectralRulerForce g v i +
        star (a i) * spectralRulerForce g (v*a+c*u) i / 361 = 0 := by
  rw [dressed_exterior_next_chi g h a c u₀ v₀ u v i hu₀ hv₀ hu hv]
  have hnonzero : (h : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hh)
  simp only [mul_eq_zero, hnonzero, false_or]

/-- The same balance is necessary and sufficient at a zero exterior site
of the exact freely turning, everywhere occupied reference. -/
theorem occupied_wave_exterior_balance_iff
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (u₀ v₀ u v : PeriodicCubicSite L → ℂ)
    (i : PeriodicCubicSite L) (hh : h ≠ 0)
    (hu₀ : u₀ i = 0) (hv₀ : v₀ i = 0)
    (hu : u i = 0) (hv : v i = 0) :
    (fullStepTangent (periodicC19Geometry L) h
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (occupiedDressedDirection u₀ v₀)
      (occupiedDressedDirection u v) i).2 2 = 0 ↔
      spectralRulerForce (periodicC19Geometry L) v i +
        star (occupiedTwoChiAmplitudes L h n 0 i) *
          spectralRulerForce (periodicC19Geometry L)
            (v * occupiedTwoChiAmplitudes L h n 0 +
              occupiedTwoChiAmplitudes L h n 2 * u) i / 361 = 0 := by
  rw [occupied_wave_axis_layer]
  exact dressed_exterior_balance_iff (periodicC19Geometry L) h
    (occupiedTwoChiAmplitudes L h n 0)
    (occupiedTwoChiAmplitudes L h n 2)
    u₀ v₀ u v i hh hu₀ hv₀ hu hv

end
end LeanWeakForce
