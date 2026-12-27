import LeanWeakForceDerivation.CubicInversion
import C19Core.Variation

/-! Exact native parity-paired response on an arbitrary Ψ–χ configuration.
No background is selected and no chiral matter readout is assumed. -/

namespace LeanWeakForce

open LeanDirac

noncomputable section

def potentialResponse (L : ℕ) [NeZero L]
    (background disturbance : State (PeriodicCubicSite L)) (eps : ℝ) : ℝ :=
  substrateC19Potential chi0 (stateLine background disturbance eps)
      (periodicC19Geometry L) -
    substrateC19Potential chi0 background (periodicC19Geometry L)

theorem pull_inversion_state_line (L : ℕ)
    (background disturbance : State (PeriodicCubicSite L)) (eps : ℝ) :
    pullState (siteInversion L) (stateLine background disturbance eps) =
      stateLine (pullState (siteInversion L) background)
        (pullState (siteInversion L) disturbance) eps := by
  rfl

theorem pull_inversion_twice (L : ℕ)
    (q : State (PeriodicCubicSite L)) :
    pullState (siteInversion L) (pullState (siteInversion L) q) = q := by
  cases q with
  | mk psi chi =>
    simp only [pullState, siteInversion]
    congr 1 <;> funext i <;> simp [invertSite_involutive L i]

theorem potential_response_covariant (L : ℕ) [NeZero L]
    (background disturbance : State (PeriodicCubicSite L)) (eps : ℝ) :
    potentialResponse L (pullState (siteInversion L) background)
      (pullState (siteInversion L) disturbance) eps =
        potentialResponse L background disturbance eps := by
  unfold potentialResponse
  rw [← pull_inversion_state_line L background disturbance eps]
  simp only [substrateC19Potential]
  have hline : substratePotential chi0
      (pullState (siteInversion L) (stateLine background disturbance eps))
      (c19Bond (periodicC19Geometry L)) =
      substratePotential chi0 (stateLine background disturbance eps)
        (c19Bond (periodicC19Geometry L)) := by
    simpa [cubicInversion] using potential_invariant
      (c19Bond (periodicC19Geometry L))
      (cubicInversion L) chi0 (stateLine background disturbance eps)
  have hbase : substratePotential chi0
      (pullState (siteInversion L) background)
      (c19Bond (periodicC19Geometry L)) =
      substratePotential chi0 background
        (c19Bond (periodicC19Geometry L)) := by
    simpa [cubicInversion] using potential_invariant
      (c19Bond (periodicC19Geometry L))
      (cubicInversion L) chi0 background
  rw [hline, hbase]

/-- Difference between the response to a native disturbance and the response
to its inverted partner at the same background. This is not yet a physical
left-minus-right weak-current observable. -/
def parityOddResponse (L : ℕ) [NeZero L]
    (background disturbance : State (PeriodicCubicSite L)) (eps : ℝ) : ℝ :=
  potentialResponse L background disturbance eps -
    potentialResponse L background (pullState (siteInversion L) disturbance) eps

/-- Exact symbolic answer: the parity-paired response difference at fixed
background is precisely the change of response when that background is
inverted. No guessed amplitude, phase, or texture enters this statement. -/
theorem parity_odd_response_eq_background_mismatch (L : ℕ) [NeZero L]
    (background disturbance : State (PeriodicCubicSite L)) (eps : ℝ) :
    parityOddResponse L background disturbance eps =
      potentialResponse L background disturbance eps -
        potentialResponse L (pullState (siteInversion L) background)
          disturbance eps := by
  unfold parityOddResponse
  have h := potential_response_covariant L
    (pullState (siteInversion L) background) disturbance eps
  rw [pull_inversion_twice L background] at h
  rw [← h]

theorem symmetric_background_no_parity_odd_response (L : ℕ) [NeZero L]
    (background disturbance : State (PeriodicCubicSite L)) (eps : ℝ)
    (hsymmetric : pullState (siteInversion L) background = background) :
    parityOddResponse L background disturbance eps = 0 := by
  rw [parity_odd_response_eq_background_mismatch, hsymmetric]
  ring

/-- Inverting the background reverses the sign of the parity-paired response. -/
theorem parity_odd_response_reverses_with_background (L : ℕ) [NeZero L]
    (background disturbance : State (PeriodicCubicSite L)) (eps : ℝ) :
    parityOddResponse L (pullState (siteInversion L) background)
        disturbance eps =
      -parityOddResponse L background disturbance eps := by
  rw [parity_odd_response_eq_background_mismatch]
  rw [pull_inversion_twice]
  rw [parity_odd_response_eq_background_mismatch]
  ring

/-- The first variation of the actual native potential obeys the same exact
inversion law. This is derived from action invariance and uniqueness of the
real derivative, not a separately postulated response rule. -/
theorem first_variation_covariant (L : ℕ) [NeZero L]
    (a : ℝ) (background disturbance : State (PeriodicCubicSite L)) :
    substratePotentialFirstVariation a
        (pullState (siteInversion L) background)
        (pullState (siteInversion L) disturbance)
        (c19Bond (periodicC19Geometry L)) =
      substratePotentialFirstVariation a background disturbance
        (c19Bond (periodicC19Geometry L)) := by
  have hfun :
      (fun eps : ℝ => substratePotential a
        (stateLine (pullState (siteInversion L) background)
          (pullState (siteInversion L) disturbance) eps)
        (c19Bond (periodicC19Geometry L))) =
      (fun eps : ℝ => substratePotential a
        (stateLine background disturbance eps)
        (c19Bond (periodicC19Geometry L))) := by
    funext eps
    rw [← pull_inversion_state_line L background disturbance eps]
    simpa [cubicInversion] using potential_invariant
      (c19Bond (periodicC19Geometry L)) (cubicInversion L) a
      (stateLine background disturbance eps)
  have hleft := substrate_potential_hasDerivAt a
    (pullState (siteInversion L) background)
    (pullState (siteInversion L) disturbance)
    (c19Bond (periodicC19Geometry L))
  have hright := substrate_potential_hasDerivAt a
    background disturbance (c19Bond (periodicC19Geometry L))
  rw [hfun] at hleft
  exact hleft.unique hright

/-- A matter-only variation changes Ψ and leaves χ free to respond under
subsequent evolution; it does not hold χ fixed in the governing equations. -/
def matterOnlyDirection {Site : Type} (matter : Site → C3) : State Site :=
  ⟨matter, fun _ => c3Zero⟩

theorem matter_only_wedge_first_variation {Site : Type}
    (background : State Site) (matter : Site → C3) (site : Site) :
    wedgeFirstVariation background (matterOnlyDirection matter) site =
      wedge (background.chi site) (matter site) := by
  funext c
  fin_cases c <;>
    simp [wedgeFirstVariation, matterOnlyDirection, c3Add, c3Zero, wedge]

theorem matter_only_site_first_variation {Site : Type}
    (a : ℝ) (background : State Site) (matter : Site → C3) (site : Site) :
    substrateSitePotentialFirstVariation a background
        (matterOnlyDirection matter) site =
      (density (background.chi site) + density (background.psi site)) *
        c3RealPair (background.psi site) (matter site) := by
  simp [substrateSitePotentialFirstVariation,
    substrateRadialWellFirstVariation, matterOnlyDirection,
    c3RealPair, c3Zero]

theorem matter_only_spring_first_variation {Site : Type}
    (background : State Site) (matter : Site → C3) (edge : Bond Site) :
    substrateChiSpringBondFirstVariation background
      (matterOnlyDirection matter) edge = 0 := by
  simp [substrateChiSpringBondFirstVariation, chiBondFirstVariation,
    matterOnlyDirection, c3RealPair, c3Zero, difference]

/-- The only neighbor-dependent first-order matter response in this action
comes through the existing Ψ–χ wedge-area bond. -/
theorem matter_only_area_first_variation {Site : Type}
    (a : ℝ) (background : State Site) (matter : Site → C3) (edge : Bond Site) :
    exteriorAreaBondFirstVariation a background
        (matterOnlyDirection matter) edge =
      edge.weight / a ^ 2 *
        c3RealPair (bondAreaDifference background edge)
          (difference
            (wedge (background.chi edge.source) (matter edge.source))
            (wedge (background.chi edge.target) (matter edge.target))) := by
  simp [exteriorAreaBondFirstVariation, bondAreaFirstVariation,
    matter_only_wedge_first_variation]

theorem matter_only_complete_first_variation {Site Edge : Type}
    [Fintype Site] [Fintype Edge]
    (a : ℝ) (background : State Site) (matter : Site → C3)
    (bond : Edge → Bond Site) :
    substratePotentialFirstVariation a background
        (matterOnlyDirection matter) bond =
      (∑ site : Site,
        (density (background.chi site) + density (background.psi site)) *
          c3RealPair (background.psi site) (matter site)) +
      ∑ edge : Edge,
        (bond edge).weight / a ^ 2 *
          c3RealPair (bondAreaDifference background (bond edge))
            (difference
              (wedge (background.chi (bond edge).source)
                (matter (bond edge).source))
              (wedge (background.chi (bond edge).target)
                (matter (bond edge).target))) := by
  simp [substratePotentialFirstVariation,
    matter_only_site_first_variation,
    matter_only_area_first_variation,
    matter_only_spring_first_variation]

/-- A constant Ψ–χ wedge across a bond has no first-order spatial matter
response on that bond. A varying wedge is therefore necessary for this
direct neighbor-dependent channel, though it is not sufficient for chirality. -/
theorem matter_only_area_zero_of_equal_endpoint_wedge {Site : Type}
    (a : ℝ) (background : State Site) (matter : Site → C3)
    (edge : Bond Site)
    (hequal :
      wedge (background.chi edge.source) (background.psi edge.source) =
        wedge (background.chi edge.target) (background.psi edge.target)) :
    exteriorAreaBondFirstVariation a background
      (matterOnlyDirection matter) edge = 0 := by
  rw [matter_only_area_first_variation]
  have hzero : bondAreaDifference background edge = c3Zero := by
    funext c
    simp [bondAreaDifference, difference, c3Zero, hequal]
  rw [hzero]
  simp [c3RealPair, c3Zero]

theorem matter_only_spatial_first_variation_zero_of_constant_wedge
    {Site Edge : Type} [Fintype Edge]
    (a : ℝ) (background : State Site) (matter : Site → C3)
    (bond : Edge → Bond Site)
    (hequal : ∀ edge : Edge,
      wedge (background.chi (bond edge).source)
          (background.psi (bond edge).source) =
        wedge (background.chi (bond edge).target)
          (background.psi (bond edge).target)) :
    (∑ edge : Edge,
      exteriorAreaBondFirstVariation a background
        (matterOnlyDirection matter) (bond edge)) = 0 := by
  apply Finset.sum_eq_zero
  intro edge _
  exact matter_only_area_zero_of_equal_endpoint_wedge
    a background matter (bond edge) (hequal edge)

def onsiteMatterResponse {Site : Type} [Fintype Site]
    (background : State Site) (matter : Site → C3) : ℝ :=
  ∑ site : Site,
    (density (background.chi site) + density (background.psi site)) *
      c3RealPair (background.psi site) (matter site)

def areaMatterResponse {Site Edge : Type} [Fintype Edge]
    (a : ℝ) (background : State Site) (matter : Site → C3)
    (bond : Edge → Bond Site) : ℝ :=
  ∑ edge : Edge,
    (bond edge).weight / a ^ 2 *
      c3RealPair (bondAreaDifference background (bond edge))
        (difference
          (wedge (background.chi (bond edge).source)
            (matter (bond edge).source))
          (wedge (background.chi (bond edge).target)
            (matter (bond edge).target)))

theorem matter_only_first_variation_eq_onsite_add_area
    {Site Edge : Type} [Fintype Site] [Fintype Edge]
    (a : ℝ) (background : State Site) (matter : Site → C3)
    (bond : Edge → Bond Site) :
    substratePotentialFirstVariation a background
        (matterOnlyDirection matter) bond =
      onsiteMatterResponse background matter +
        areaMatterResponse a background matter bond := by
  exact matter_only_complete_first_variation a background matter bond

def invertMatter (L : ℕ)
    (matter : PeriodicCubicSite L → C3) : PeriodicCubicSite L → C3 :=
  fun site => matter (invertSite L site)

/-- First-order parity-paired matter response at one arbitrary Ψ–χ state. -/
def matterFirstOrderOdd (L : ℕ) [NeZero L]
    (background : State (PeriodicCubicSite L))
    (matter : PeriodicCubicSite L → C3) : ℝ :=
  substratePotentialFirstVariation chi0 background
      (matterOnlyDirection matter) (c19Bond (periodicC19Geometry L)) -
    substratePotentialFirstVariation chi0 background
      (matterOnlyDirection (invertMatter L matter))
      (c19Bond (periodicC19Geometry L))

/-- Exact symbolic polynomial split. Any local density asymmetry is in the
first bracket; the only direct neighbor-dependent matter asymmetry is in
the wedge-area second bracket. No χ spring term survives at first order. -/
theorem matter_first_order_odd_eq_onsite_add_area (L : ℕ) [NeZero L]
    (background : State (PeriodicCubicSite L))
    (matter : PeriodicCubicSite L → C3) :
    matterFirstOrderOdd L background matter =
      (onsiteMatterResponse background matter -
        onsiteMatterResponse background (invertMatter L matter)) +
      (areaMatterResponse chi0 background matter
          (c19Bond (periodicC19Geometry L)) -
        areaMatterResponse chi0 background (invertMatter L matter)
          (c19Bond (periodicC19Geometry L))) := by
  unfold matterFirstOrderOdd
  rw [matter_only_first_variation_eq_onsite_add_area,
    matter_only_first_variation_eq_onsite_add_area]
  ring

theorem matter_first_order_odd_eq_background_mismatch
    (L : ℕ) [NeZero L]
    (background : State (PeriodicCubicSite L))
    (matter : PeriodicCubicSite L → C3) :
    matterFirstOrderOdd L background matter =
      substratePotentialFirstVariation chi0 background
          (matterOnlyDirection matter)
          (c19Bond (periodicC19Geometry L)) -
        substratePotentialFirstVariation chi0
          (pullState (siteInversion L) background)
          (matterOnlyDirection matter)
          (c19Bond (periodicC19Geometry L)) := by
  have h := first_variation_covariant L chi0
    (pullState (siteInversion L) background) (matterOnlyDirection matter)
  rw [pull_inversion_twice L background] at h
  unfold matterFirstOrderOdd
  have hp : pullState (siteInversion L) (matterOnlyDirection matter) =
      matterOnlyDirection (invertMatter L matter) := by
    rfl
  rw [hp] at h
  rw [← h]

theorem symmetric_background_no_matter_first_order_odd
    (L : ℕ) [NeZero L]
    (background : State (PeriodicCubicSite L))
    (matter : PeriodicCubicSite L → C3)
    (hsymmetric : pullState (siteInversion L) background = background) :
    matterFirstOrderOdd L background matter = 0 := by
  rw [matter_first_order_odd_eq_background_mismatch, hsymmetric]
  ring

end
end LeanWeakForce
