import LeanWeakForceDerivation.SymbolicResponse

/-! The occupied response of the unchanged native action. The registered
free Dirac readout is proved at zero matter background; this file tests the
first algebraic condition for carrying that readout into occupied matter. -/

namespace LeanWeakForce

open LeanDirac

noncomputable section

def occupiedPsi (p : ℝ) : C3 :=
  fun c => if c = 0 then (p : ℂ) else 0

def axialChi (r : ℝ) : C3 :=
  fun c => if c = 2 then (r : ℂ) else 0

def firstPolarization (p e : ℝ) : C3 :=
  fun c => if c = 0 then ((p + e : ℝ) : ℂ) else 0

def secondPolarization (p e : ℝ) : C3 :=
  fun c => if c = 0 then (p : ℂ) else if c = 1 then (e : ℂ) else 0

def constantNativeState {Site : Type} (psi chi : C3) : State Site where
  psi := fun _ => psi
  chi := fun _ => chi

theorem uniform_bond_area_zero {Site : Type} (psi chi : C3)
    (edge : Bond Site) :
    exteriorAreaBond chi0 (constantNativeState psi chi) edge = 0 := by
  simp [exteriorAreaBond, constantNativeState,
    difference, density]

theorem uniform_bond_spring_zero {Site : Type} (psi chi : C3)
    (edge : Bond Site) :
    substrateChiSpringBond (constantNativeState psi chi) edge = 0 := by
  simp [substrateChiSpringBond, constantNativeState,
    difference, density]

theorem constant_native_potential {Site Edge : Type}
    [Fintype Site] [Fintype Edge] (psi chi : C3)
    (bond : Edge → Bond Site) :
    substratePotential chi0 (constantNativeState psi chi) bond =
      ∑ site : Site, substrateSitePotential chi0
        (constantNativeState psi chi) site := by
  simp [substratePotential, uniform_bond_area_zero,
    uniform_bond_spring_zero]

theorem occupied_site_polarization_curvature (p r e : ℝ) :
    (substrateSitePotential chi0
        (constantNativeState (firstPolarization p e) (axialChi r)) () +
      substrateSitePotential chi0
        (constantNativeState (firstPolarization p (-e)) (axialChi r)) () -
      2 * substrateSitePotential chi0
        (constantNativeState (occupiedPsi p) (axialChi r)) ()) -
    (substrateSitePotential chi0
        (constantNativeState (secondPolarization p e) (axialChi r)) () +
      substrateSitePotential chi0
        (constantNativeState (secondPolarization p (-e)) (axialChi r)) () -
      2 * substrateSitePotential chi0
        (constantNativeState (occupiedPsi p) (axialChi r)) ()) =
      2 * p ^ 2 * e ^ 2 := by
  simp [substrateSitePotential, constantNativeState, occupiedPsi,
    axialChi, firstPolarization, secondPolarization,
    density, Fin.sum_univ_succ, Complex.normSq, substrateRadialWell]
  ring

/-- The entire directed C19 action has the same occupied polarization
curvature gap. The bond terms vanish because this particular preparation is
spatially uniform; no bond or onsite term has been omitted. -/
theorem occupied_c19_polarization_curvature
    {Site : Type} [Fintype Site] (geometry : C19Lattice Site)
    (p r e : ℝ) :
    (substrateC19Potential chi0
        (constantNativeState (firstPolarization p e) (axialChi r)) geometry +
      substrateC19Potential chi0
        (constantNativeState (firstPolarization p (-e)) (axialChi r)) geometry -
      2 * substrateC19Potential chi0
        (constantNativeState (occupiedPsi p) (axialChi r)) geometry) -
    (substrateC19Potential chi0
        (constantNativeState (secondPolarization p e) (axialChi r)) geometry +
      substrateC19Potential chi0
        (constantNativeState (secondPolarization p (-e)) (axialChi r)) geometry -
      2 * substrateC19Potential chi0
        (constantNativeState (occupiedPsi p) (axialChi r)) geometry) =
      (Fintype.card Site : ℝ) * (2 * p ^ 2 * e ^ 2) := by
  simp only [substrateC19Potential, constant_native_potential]
  simp [substrateSitePotential, constantNativeState, occupiedPsi,
    axialChi, firstPolarization, secondPolarization, density,
    Fin.sum_univ_succ, Complex.normSq, substrateRadialWell]
  ring

theorem occupied_c19_polarization_curvature_positive
    {Site : Type} [Fintype Site] [Nonempty Site]
    (geometry : C19Lattice Site) (p r e : ℝ)
    (hp : p ≠ 0) (he : e ≠ 0) :
    0 <
    (substrateC19Potential chi0
        (constantNativeState (firstPolarization p e) (axialChi r)) geometry +
      substrateC19Potential chi0
        (constantNativeState (firstPolarization p (-e)) (axialChi r)) geometry -
      2 * substrateC19Potential chi0
        (constantNativeState (occupiedPsi p) (axialChi r)) geometry) -
    (substrateC19Potential chi0
        (constantNativeState (secondPolarization p e) (axialChi r)) geometry +
      substrateC19Potential chi0
        (constantNativeState (secondPolarization p (-e)) (axialChi r)) geometry -
      2 * substrateC19Potential chi0
        (constantNativeState (occupiedPsi p) (axialChi r)) geometry) := by
  rw [occupied_c19_polarization_curvature]
  have hsites : 0 < (Fintype.card Site : ℝ) := by exact_mod_cast Fintype.card_pos
  positivity

theorem uniform_matter_is_occupied {Site : Type} (p r : ℝ) (hp : p ≠ 0) :
    OccupiedMatterBackground
      (constantNativeState (occupiedPsi p) (axialChi r) : State Site) := by
  refine ⟨fun site => ?_⟩
  simp [matterBackgroundDensity, constantNativeState, occupiedPsi,
    density, Fin.sum_univ_succ, Complex.normSq, hp]

/-- Positive matter occupancy alone does not imply a native mirror-paired
response. This is a background control, not a claim that a uniform occupied
state remains static under the free native update. -/
theorem uniform_occupied_no_parity_odd_response
    (L : ℕ) [NeZero L] (p r : ℝ) (hp : p ≠ 0)
    (disturbance : State (PeriodicCubicSite L)) (eps : ℝ) :
    OccupiedMatterBackground
        (constantNativeState (occupiedPsi p) (axialChi r) :
          State (PeriodicCubicSite L)) ∧
      parityOddResponse L
        (constantNativeState (occupiedPsi p) (axialChi r))
        disturbance eps = 0 := by
  constructor
  · exact uniform_matter_is_occupied p r hp
  · apply symmetric_background_no_parity_odd_response
    rfl

end
end LeanWeakForce
