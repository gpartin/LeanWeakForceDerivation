import LeanWeakForceDerivation.OccupiedDressedSector

/-! Test of the proposed χ=19 fixed surroundings against the unchanged
native action. This is a uniform far-field control, not an electron model. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

def occupiedFrozenCandidate (L : ℕ) [NeZero L] :
    State (PeriodicCubicSite L) := uniformRadialLayer L 1 19

theorem occupied_frozen_candidate_density
    (L : ℕ) [NeZero L] (i : PeriodicCubicSite L) :
    density ((occupiedFrozenCandidate L).psi i) = 1 := by
  norm_num [occupiedFrozenCandidate, uniformRadialLayer,
    calibrationLayer, stateOfLayer, density, Fin.sum_univ_three,
    Complex.normSq]

theorem occupied_frozen_candidate_chi
    (L : ℕ) [NeZero L] (i : PeriodicCubicSite L) :
    (occupiedFrozenCandidate L).chi i 0 = 19 := by
  rfl

/-- Even with no core perturbation, unit matter density pushes the χ=19
far field. The C19 spatial terms vanish in this uniform control. -/
theorem occupied_frozen_candidate_chi_force
    (L : ℕ) [NeZero L] (i : PeriodicCubicSite L) :
    (LeanGauge.acceleration (occupiedFrozenCandidate L)
      (c19Bond (periodicC19Geometry L))).chi i 0 = -19 := by
  have hv := congrArg
    (fun v : VectorLayer (PeriodicCubicSite L) => (v i).2 0)
    (native_vector_force (periodicC19Geometry L)
      (occupiedFrozenCandidate L))
  rw [show occupiedFrozenCandidate L = uniformRadialLayer L 1 19 from rfl] at hv
  rw [(uniform_radial_force_block L 1 19 i).2] at hv
  norm_num [uniformChiForce, calibrationWell] at hv ⊢
  exact hv

/-- A repeated, frozen χ=19 input on two committed layers does not
remain frozen after the actual synchronous V3.7 step. -/
theorem occupied_frozen_candidate_next_chi
    (L : ℕ) [NeZero L] (i : PeriodicCubicSite L) :
    (LeanGauge.advance (1 / 19)
      (c19Bond (periodicC19Geometry L))
      (occupiedFrozenCandidate L) (occupiedFrozenCandidate L)).chi i 0 =
      (19 - 1 / 19 : ℂ) := by
  simp only [LeanGauge.advance]
  rw [occupied_frozen_candidate_chi_force,
    occupied_frozen_candidate_chi]
  norm_num

theorem occupied_frozen_candidate_cannot_stay_fixed
    (L : ℕ) [NeZero L] (i : PeriodicCubicSite L) :
    (LeanGauge.advance (1 / 19)
      (c19Bond (periodicC19Geometry L))
      (occupiedFrozenCandidate L) (occupiedFrozenCandidate L)).chi i 0 ≠
      (occupiedFrozenCandidate L).chi i 0 := by
  rw [occupied_frozen_candidate_next_chi,
    occupied_frozen_candidate_chi]
  norm_num

/-- The native alternative keeps |χ|=19 while its complex direction
turns freely with the occupied Ψ clock. It is not a held site value. -/
theorem occupied_rotating_exterior_chi_density
    (L : ℕ) [NeZero L] (n : ℕ)
    (i : PeriodicCubicSite L) :
    density ((occupiedUniformHistory L n).chi i) = 361 := by
  have hnorm : Complex.normSq (clockAmplitude 361 (1 / 19)
      (calibrationChiRate 1 0 361 0) n) = 361 := by
    rw [clock_norm 361 (1 / 19)
      (calibrationChiRate 1 0 361 0) n
      (by norm_num [centeredPhaseRateSq, calibrationChiRate,
        calibrationWell])]
    norm_num [Complex.normSq]
  simpa [occupiedUniformHistory, calibrationHistory, calibrationLayer,
    stateOfLayer, density, Fin.sum_univ_three] using hnorm

/-- The same obstruction is local. An arbitrary electron core elsewhere
cannot hold a remote occupied cube at χ=19 when its entire C19 neighborhood
still has the proposed frozen exterior values. -/
theorem occupied_frozen_exterior_chi_force
    {Site : Type} (g : C19Lattice Site) (a c : Site → ℂ) (i : Site)
    (hai : a i = 1) (hci : c i = 19)
    (hneighbors : ∀ n, a (g.neighbor i n) = 1 ∧
      c (g.neighbor i n) = 19) :
    (vectorForce g (occupiedAxisLayer a c) i).2 2 = -19 := by
  have hlc : spectralRulerForce g c i = 0 := by
    unfold spectralRulerForce
    apply Finset.sum_eq_zero
    intro n _
    rw [(hneighbors n).2, hci]
    simp
  have hlca : spectralRulerForce g (c*a) i = 0 := by
    unfold spectralRulerForce
    apply Finset.sum_eq_zero
    intro n _
    simp [(hneighbors n).1, (hneighbors n).2, hai, hci]
  have heq : occupiedAxisLayer a c =
      planarMatterLayer a (fun _ => 0) c := by
    funext j
    apply Prod.ext <;> funext k <;> fin_cases k <;>
      simp [occupiedAxisLayer, planarMatterLayer]
  rw [heq, planar_force_exact]
  norm_num [planarMatterLayer, planarChiForce, hai, hci,
    hlc, hlca, calibrationWell, Complex.normSq]

theorem occupied_frozen_exterior_next_chi
    {Site : Type} [Fintype Site] (g : C19Lattice Site)
    (old : State Site) (a c : Site → ℂ) (i : Site)
    (hold : old.chi i 2 = 19)
    (hai : a i = 1) (hci : c i = 19)
    (hneighbors : ∀ n, a (g.neighbor i n) = 1 ∧
      c (g.neighbor i n) = 19) :
    (LeanGauge.advance (1 / 19) (c19Bond g) old
      (stateOfLayer (occupiedAxisLayer a c))).chi i 2 =
      (19 - 1 / 19 : ℂ) := by
  have hacc :
      (LeanGauge.acceleration (stateOfLayer (occupiedAxisLayer a c))
        (c19Bond g)).chi i 2 = -19 := by
    have hv := congrArg (fun v : VectorLayer Site => (v i).2 2)
      (native_vector_force g (stateOfLayer (occupiedAxisLayer a c)))
    rw [vectorLayer_stateOfLayer,
      occupied_frozen_exterior_chi_force g a c i hai hci hneighbors] at hv
    exact hv
  simp only [LeanGauge.advance]
  rw [hacc, hold]
  simp [stateOfLayer, occupiedAxisLayer, hci]
  norm_num

end
end LeanWeakForce
