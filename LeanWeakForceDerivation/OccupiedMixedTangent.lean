import LeanWeakForceDerivation.OccupiedTangent
import LeanDirac.FinitePeriodicSector

/-! Exact matter-to-regulator mixed tangent of the unchanged V3.7 action.
Both fields and all directed C19 bonds remain in the expression. -/

namespace LeanWeakForce

open LeanDirac

noncomputable section

def chiOnlyDirection {Site : Type} (chiVariation : Site → C3) : State Site where
  psi := fun _ => c3Zero
  chi := chiVariation

def mixedWedge {Site : Type} (matter chiVariation : Site → C3)
    (site : Site) : C3 :=
  wedge (chiVariation site) (matter site)

def bondMixedWedge {Site : Type} (matter chiVariation : Site → C3)
    (edge : Bond Site) : C3 :=
  difference (mixedWedge matter chiVariation edge.source)
    (mixedWedge matter chiVariation edge.target)

theorem chi_test_onsite_increment {Site : Type}
    (b : State Site) (matter chiVariation : Site → C3)
    (site : Site) (eps : ℝ) :
    substrateSitePotentialFirstVariation chi0
        (stateLine b (matterOnlyDirection matter) eps)
        (chiOnlyDirection chiVariation) site -
      substrateSitePotentialFirstVariation chi0 b
        (chiOnlyDirection chiVariation) site =
      (2 * eps * c3RealPair (b.psi site) (matter site) +
        eps ^ 2 * density (matter site)) *
          c3RealPair (b.chi site) (chiVariation site) := by
  have hdensity := density_quadratic_line_exact
    (b.psi site) (matter site) c3Zero eps
  have hline : c3QuadraticLine (b.psi site) (matter site) c3Zero eps =
      (stateLine b (matterOnlyDirection matter) eps).psi site := by
    funext c
    simp [c3QuadraticLine, c3Line, c3Add, c3ScaleReal,
      stateLine, matterOnlyDirection, c3Zero]
  rw [hline] at hdensity
  simp [substrateSitePotentialFirstVariation,
    substrateRadialWellFirstVariation, stateLine,
    matterOnlyDirection, chiOnlyDirection, c3Line,
    c3Add, c3ScaleReal, c3Zero, c3RealPair] at hdensity ⊢
  have hzero : density c3Zero = 0 := by simp [density, c3Zero]
  simp only [hzero, mul_zero, add_zero] at hdensity
  rw [hdensity]
  ring

theorem matter_line_bond_area_difference {Site : Type}
    (b : State Site) (matter : Site → C3)
    (edge : Bond Site) (eps : ℝ) :
    bondAreaDifference (stateLine b (matterOnlyDirection matter) eps) edge =
      c3Line (bondAreaDifference b edge)
        (bondAreaFirstVariation b (matterOnlyDirection matter) edge) eps := by
  rw [bond_area_state_line_exact]
  have hzero : bondAreaSecondVariation
      (matterOnlyDirection matter) edge = c3Zero := by
    funext c
    simp [bondAreaSecondVariation, wedgeSecondVariation,
      matterOnlyDirection, difference, c3Zero, wedge]
  rw [hzero]
  funext c
  simp [c3QuadraticLine, c3Line, c3Add, c3ScaleReal, c3Zero]

theorem chi_test_bond_area_first_variation_line {Site : Type}
    (b : State Site) (matter chiVariation : Site → C3)
    (edge : Bond Site) (eps : ℝ) :
    bondAreaFirstVariation
        (stateLine b (matterOnlyDirection matter) eps)
        (chiOnlyDirection chiVariation) edge =
      c3Line (bondAreaFirstVariation b (chiOnlyDirection chiVariation) edge)
        (bondMixedWedge matter chiVariation edge) eps := by
  funext c
  fin_cases c <;> simp [bondAreaFirstVariation, wedgeFirstVariation,
    bondMixedWedge, mixedWedge, stateLine,
    matterOnlyDirection, chiOnlyDirection, c3Line, c3Add,
    c3ScaleReal, c3Zero, difference, wedge] <;> ring

theorem real_pair_two_lines (a b c d : C3) (eps : ℝ) :
    c3RealPair (c3Line a b eps) (c3Line c d eps) =
      c3RealPair a c +
      eps * (c3RealPair b c + c3RealPair a d) +
      eps ^ 2 * c3RealPair b d := by
  simp [c3RealPair, c3Line, c3Add, c3ScaleReal,
    Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im]
  ring

theorem chi_test_area_increment {Site : Type}
    (b : State Site) (matter chiVariation : Site → C3)
    (edge : Bond Site) (eps : ℝ) :
    exteriorAreaBondFirstVariation chi0
        (stateLine b (matterOnlyDirection matter) eps)
        (chiOnlyDirection chiVariation) edge -
      exteriorAreaBondFirstVariation chi0 b
        (chiOnlyDirection chiVariation) edge =
      eps * (edge.weight / chi0 ^ 2) *
        (c3RealPair
            (bondAreaFirstVariation b (matterOnlyDirection matter) edge)
            (bondAreaFirstVariation b (chiOnlyDirection chiVariation) edge) +
          c3RealPair (bondAreaDifference b edge)
            (bondMixedWedge matter chiVariation edge)) +
      eps ^ 2 * (edge.weight / chi0 ^ 2) *
        c3RealPair
          (bondAreaFirstVariation b (matterOnlyDirection matter) edge)
          (bondMixedWedge matter chiVariation edge) := by
  unfold exteriorAreaBondFirstVariation
  rw [matter_line_bond_area_difference,
    chi_test_bond_area_first_variation_line, real_pair_two_lines]
  ring

theorem chi_test_spring_increment {Site : Type}
    (b : State Site) (matter chiVariation : Site → C3)
    (edge : Bond Site) (eps : ℝ) :
    substrateChiSpringBondFirstVariation
        (stateLine b (matterOnlyDirection matter) eps)
        (chiOnlyDirection chiVariation) edge =
      substrateChiSpringBondFirstVariation b
        (chiOnlyDirection chiVariation) edge := by
  simp [substrateChiSpringBondFirstVariation, chiBondDifference,
    stateLine, matterOnlyDirection, c3Line]

/-- The exact matter-to-regulator block of the native potential Hessian.
It includes onsite feedback and both area-bond cross terms. -/
def matterChiMixedHessian {Site Edge : Type} [Fintype Site] [Fintype Edge]
    (b : State Site) (matter chiVariation : Site → C3)
    (bond : Edge → Bond Site) : ℝ :=
  (Finset.univ.sum fun site =>
    2 * c3RealPair (b.psi site) (matter site) *
      c3RealPair (b.chi site) (chiVariation site)) +
  Finset.univ.sum fun edge =>
    (bond edge).weight / chi0 ^ 2 *
      (c3RealPair
          (bondAreaFirstVariation b (matterOnlyDirection matter) (bond edge))
          (bondAreaFirstVariation b (chiOnlyDirection chiVariation) (bond edge)) +
        c3RealPair (bondAreaDifference b (bond edge))
          (bondMixedWedge matter chiVariation (bond edge)))

def matterChiMixedRemainder {Site Edge : Type} [Fintype Site] [Fintype Edge]
    (b : State Site) (matter chiVariation : Site → C3)
    (bond : Edge → Bond Site) : ℝ :=
  (Finset.univ.sum fun site =>
    density (matter site) * c3RealPair (b.chi site) (chiVariation site)) +
  Finset.univ.sum fun edge =>
    (bond edge).weight / chi0 ^ 2 *
      c3RealPair
        (bondAreaFirstVariation b (matterOnlyDirection matter) (bond edge))
        (bondMixedWedge matter chiVariation (bond edge))

/-- Exact finite-amplitude change in the full χ equation's variational source.
The χ spring cancels because only Ψ is varied; the area terms do not. -/
theorem matter_chi_first_variation_increment {Site Edge : Type}
    [Fintype Site] [Fintype Edge]
    (b : State Site) (matter chiVariation : Site → C3)
    (bond : Edge → Bond Site) (eps : ℝ) :
    substratePotentialFirstVariation chi0
        (stateLine b (matterOnlyDirection matter) eps)
        (chiOnlyDirection chiVariation) bond -
      substratePotentialFirstVariation chi0 b
        (chiOnlyDirection chiVariation) bond =
      eps * matterChiMixedHessian b matter chiVariation bond +
        eps ^ 2 * matterChiMixedRemainder b matter chiVariation bond := by
  simp only [substratePotentialFirstVariation, matterChiMixedHessian,
    matterChiMixedRemainder]
  calc
    _ = (Finset.univ.sum fun site =>
          substrateSitePotentialFirstVariation chi0
            (stateLine b (matterOnlyDirection matter) eps)
            (chiOnlyDirection chiVariation) site -
          substrateSitePotentialFirstVariation chi0 b
            (chiOnlyDirection chiVariation) site) +
        (Finset.univ.sum fun edge =>
          exteriorAreaBondFirstVariation chi0
            (stateLine b (matterOnlyDirection matter) eps)
            (chiOnlyDirection chiVariation) (bond edge) -
          exteriorAreaBondFirstVariation chi0 b
            (chiOnlyDirection chiVariation) (bond edge)) +
        (Finset.univ.sum fun edge =>
          substrateChiSpringBondFirstVariation
            (stateLine b (matterOnlyDirection matter) eps)
            (chiOnlyDirection chiVariation) (bond edge) -
          substrateChiSpringBondFirstVariation b
            (chiOnlyDirection chiVariation) (bond edge)) := by
          simp only [Finset.sum_sub_distrib]
          ring
    _ = _ := by
      simp_rw [chi_test_onsite_increment, chi_test_area_increment,
        chi_test_spring_increment]
      simp only [sub_self, Finset.sum_const_zero]
      have hsite (a d c : ℝ) :
          (2 * eps * a + eps ^ 2 * d) * c =
            eps * (2 * a * c) + eps ^ 2 * (d * c) := by ring
      have hedge (w a d c : ℝ) :
          eps * w * (a + d) + eps ^ 2 * w * c =
            eps * (w * (a + d)) + eps ^ 2 * (w * c) := by ring
      simp_rw [hsite, hedge]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

/-- The exact mixed derivative at any finite occupied configuration. A
Ψ-only tangent closes under the χ equation only if this coefficient vanishes
for every χ test direction. -/
theorem matter_chi_mixed_tangent {Site Edge : Type}
    [Fintype Site] [Fintype Edge]
    (b : State Site) (matter chiVariation : Site → C3)
    (bond : Edge → Bond Site) :
    AnalyticHasDerivAt
      (fun eps : ℝ => substratePotentialFirstVariation chi0
        (stateLine b (matterOnlyDirection matter) eps)
        (chiOnlyDirection chiVariation) bond)
      (matterChiMixedHessian b matter chiVariation bond) 0 := by
  have hfun :
      (fun eps : ℝ => substratePotentialFirstVariation chi0
        (stateLine b (matterOnlyDirection matter) eps)
        (chiOnlyDirection chiVariation) bond) =
      (fun eps : ℝ =>
        substratePotentialFirstVariation chi0 b
          (chiOnlyDirection chiVariation) bond +
        eps * matterChiMixedHessian b matter chiVariation bond +
        eps ^ 2 * matterChiMixedRemainder b matter chiVariation bond) := by
    funext eps
    have h := matter_chi_first_variation_increment b matter chiVariation bond eps
    linarith
  rw [hfun]
  convert ((hasDerivAt_const (𝕜 := ℝ) 0
    (substratePotentialFirstVariation chi0 b
      (chiOnlyDirection chiVariation) bond)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const
        (matterChiMixedHessian b matter chiVariation bond))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const
        (matterChiMixedRemainder b matter chiVariation bond)) using 1
  · funext eps
    simp only [Pi.add_apply, id_eq]
  · norm_num

/-- Apply the unchanged full-action mixed block to the already registered
two-channel free Dirac tangent embedding. Its χ coordinate is zero by
construction; on an occupied state its χ source is this mixed Hessian. -/
theorem dirac_embedding_chi_source
    {L : ℕ} [NeZero L] {momentum : LatticeMomentum}
    (mode : PeriodicC19FourierMode L momentum)
    (position : UniformCell2) {Edge : Type} [Fintype Edge]
    (b : State (PeriodicCubicSite L))
    (chiVariation : PeriodicCubicSite L → C3)
    (bond : Edge → Bond (PeriodicCubicSite L)) :
    AnalyticHasDerivAt
      (fun eps : ℝ => substratePotentialFirstVariation chi0
        (stateLine b (periodicNativeTangentState mode position) eps)
        (chiOnlyDirection chiVariation) bond)
      (matterChiMixedHessian b
        (periodicNativeTangentState mode position).psi
        chiVariation bond) 0 := by
  have hdir : periodicNativeTangentState mode position =
      matterOnlyDirection (periodicNativeTangentState mode position).psi := by
    rfl
  rw [hdir]
  exact matter_chi_mixed_tangent b
    (periodicNativeTangentState mode position).psi chiVariation bond

/-- The zero-momentum first transverse component of the free Dirac
embedding, with unit complex amplitude. -/
def firstDiracModePosition : UniformCell2 :=
  fun c => if c = 0 then 1 else 0

theorem first_dirac_zero_mode_is_uniform
    (L : ℕ) [NeZero L] :
    (periodicNativeTangentState (periodicC19ZeroMode L)
      firstDiracModePosition).psi =
      (fun _ : PeriodicCubicSite L => occupiedPsi 1) := by
  funext site c
  fin_cases c <;>
    simp [periodicNativeTangentState, periodicModeField,
      periodicC19ZeroMode, firstDiracModePosition, occupiedPsi]

theorem first_dirac_zero_mode_line
    (L : ℕ) [NeZero L] (p r eps : ℝ) :
    stateLine (constantNativeState (occupiedPsi p) (axialChi r))
        (periodicNativeTangentState (periodicC19ZeroMode L)
          firstDiracModePosition) eps =
      constantNativeState (firstPolarization p eps) (axialChi r) := by
  have hp :
      (stateLine (constantNativeState (occupiedPsi p) (axialChi r))
        (periodicNativeTangentState (periodicC19ZeroMode L)
          firstDiracModePosition) eps).psi =
      (constantNativeState (firstPolarization p eps) (axialChi r)).psi := by
    funext site c
    fin_cases c <;>
      simp [stateLine, constantNativeState, periodicNativeTangentState,
        periodicModeField, periodicC19ZeroMode, firstDiracModePosition,
        firstPolarization, occupiedPsi, c3Line, c3Add, c3ScaleReal]
  have hc :
      (stateLine (constantNativeState (occupiedPsi p) (axialChi r))
        (periodicNativeTangentState (periodicC19ZeroMode L)
          firstDiracModePosition) eps).chi =
      (constantNativeState (firstPolarization p eps) (axialChi r)).chi := by
    funext site c
    fin_cases c <;>
      simp [stateLine, constantNativeState, periodicNativeTangentState,
        periodicModeField, periodicC19ZeroMode, firstDiracModePosition,
        axialChi, c3Line, c3Add, c3ScaleReal]
  exact congrArg₂ State.mk hp hc

/-- The registered free Dirac zero mode is not closed under the χ equation
on this explicit occupied state: its exact mixed coefficient is 2pr per
site, rather than zero. This is a scoped counterexample, not a no-go for
every occupied reference or every electron mode. -/
theorem occupied_dirac_zero_mode_chi_leakage
    (L : ℕ) [NeZero L] {Edge : Type} [Fintype Edge]
    (bond : Edge → Bond (PeriodicCubicSite L)) (p r : ℝ) :
    matterChiMixedHessian
        (constantNativeState (occupiedPsi p) (axialChi r))
        (periodicNativeTangentState (periodicC19ZeroMode L)
          firstDiracModePosition).psi
        (fun _ => axialChi 1) bond =
      (Fintype.card (PeriodicCubicSite L) : ℝ) * 2 * p * r := by
  have h := dirac_embedding_chi_source
    (periodicC19ZeroMode L) firstDiracModePosition
    (constantNativeState (occupiedPsi p) (axialChi r))
    (fun _ => axialChi 1) bond
  have hline := first_dirac_zero_mode_line L p r
  have heq : (fun eps : ℝ => substratePotentialFirstVariation chi0
      (stateLine (constantNativeState (occupiedPsi p) (axialChi r))
        (periodicNativeTangentState (periodicC19ZeroMode L)
          firstDiracModePosition) eps)
      uniformRadialChiDirection bond) =
      (fun eps : ℝ => substratePotentialFirstVariation chi0
        (constantNativeState (firstPolarization p eps) (axialChi r))
        uniformRadialChiDirection bond) := by
    funext eps
    rw [hline eps]
  have hchi :
      (chiOnlyDirection (fun _ : PeriodicCubicSite L => axialChi 1)) =
      uniformRadialChiDirection := by
    rfl
  rw [hchi] at h
  rw [heq] at h
  exact h.unique (occupied_uniform_chi_mixed_tangent bond p r)

theorem occupied_dirac_zero_mode_chi_leakage_ne_zero
    (L : ℕ) [NeZero L] {Edge : Type} [Fintype Edge]
    (bond : Edge → Bond (PeriodicCubicSite L)) (p r : ℝ)
    (hp : p ≠ 0) (hr : r ≠ 0) :
    matterChiMixedHessian
        (constantNativeState (occupiedPsi p) (axialChi r))
        (periodicNativeTangentState (periodicC19ZeroMode L)
          firstDiracModePosition).psi
        (fun _ => axialChi 1) bond ≠ 0 := by
  rw [occupied_dirac_zero_mode_chi_leakage L bond p r]
  exact occupied_uniform_chi_mixed_tangent_ne_zero bond p r hp hr

/-- The preceding nonclosure occurs on the actual periodic weighted C19
stencil, not merely on an abstract bond list. -/
theorem occupied_dirac_zero_mode_c19_chi_leakage_ne_zero
    (L : ℕ) [NeZero L] (p r : ℝ)
    (hp : p ≠ 0) (hr : r ≠ 0) :
    matterChiMixedHessian
        (constantNativeState (occupiedPsi p) (axialChi r))
        (periodicNativeTangentState (periodicC19ZeroMode L)
          firstDiracModePosition).psi
        (fun _ => axialChi 1)
        (c19Bond (periodicC19Geometry L)) ≠ 0 :=
  occupied_dirac_zero_mode_chi_leakage_ne_zero L
    (c19Bond (periodicC19Geometry L)) p r hp hr

end
end LeanWeakForce
