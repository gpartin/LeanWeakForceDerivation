import C19Core.Action

/-!
# Spatial inversion control for the unchanged C19 action

The full finite C19 action is invariant under a permutation of sites and
directed bonds that preserves their incidence and weights. Spatial inversion
is one such automorphism on the usual periodic cube. This is a parity control,
not a chiral weak interaction or a derivation of weak parity violation.
-/

namespace LeanWeakForce

open LeanDirac BigOperators

variable {Site : Type} {Edge : Type*}

noncomputable section

def pullState (siteMap : Equiv.Perm Site) (q : State Site) : State Site where
  psi := fun i => q.psi (siteMap i)
  chi := fun i => q.chi (siteMap i)

def pullVelocity (siteMap : Equiv.Perm Site) (v : Velocity Site) : Velocity Site where
  psiDot := fun i => v.psiDot (siteMap i)
  chiDot := fun i => v.chiDot (siteMap i)

/-- A weighted directed graph automorphism of the native bond list. -/
structure BondAutomorphism (bond : Edge → Bond Site) where
  siteMap : Equiv.Perm Site
  edgeMap : Equiv.Perm Edge
  source : ∀ e, (bond (edgeMap e)).source = siteMap (bond e).source
  target : ∀ e, (bond (edgeMap e)).target = siteMap (bond e).target
  weight : ∀ e, (bond (edgeMap e)).weight = (bond e).weight

theorem site_potential_pull (siteMap : Equiv.Perm Site)
    (a : ℝ) (q : State Site) (i : Site) :
    substrateSitePotential a (pullState siteMap q) i =
      substrateSitePotential a q (siteMap i) := by
  rfl

theorem area_bond_pull (bond : Edge → Bond Site)
    (sym : BondAutomorphism bond) (a : ℝ) (q : State Site) (e : Edge) :
    exteriorAreaBond a (pullState sym.siteMap q) (bond e) =
      exteriorAreaBond a q (bond (sym.edgeMap e)) := by
  simp [exteriorAreaBond, pullState, sym.source, sym.target, sym.weight]

theorem chi_spring_pull (bond : Edge → Bond Site)
    (sym : BondAutomorphism bond) (q : State Site) (e : Edge) :
    substrateChiSpringBond (pullState sym.siteMap q) (bond e) =
      substrateChiSpringBond q (bond (sym.edgeMap e)) := by
  simp [substrateChiSpringBond, pullState, sym.source, sym.target, sym.weight]

/-- The native potential has no parity-odd term on a bond-preserving lattice. -/
theorem potential_invariant [Fintype Site] [Fintype Edge] (bond : Edge → Bond Site)
    (sym : BondAutomorphism bond) (a : ℝ) (q : State Site) :
    substratePotential a (pullState sym.siteMap q) bond =
      substratePotential a q bond := by
  unfold substratePotential
  simp only [site_potential_pull, area_bond_pull bond sym,
    chi_spring_pull bond sym]
  have hs : (∑ i : Site, substrateSitePotential a q (sym.siteMap i)) =
      ∑ i : Site, substrateSitePotential a q i := by
    apply Fintype.sum_equiv sym.siteMap
    intro i
    rfl
  have ha : (∑ e : Edge, exteriorAreaBond a q (bond (sym.edgeMap e))) =
      ∑ e : Edge, exteriorAreaBond a q (bond e) := by
    apply Fintype.sum_equiv sym.edgeMap
    intro e
    rfl
  have hc : (∑ e : Edge, substrateChiSpringBond q (bond (sym.edgeMap e))) =
      ∑ e : Edge, substrateChiSpringBond q (bond e) := by
    apply Fintype.sum_equiv sym.edgeMap
    intro e
    rfl
  rw [hs, ha, hc]

theorem kinetic_invariant [Fintype Site] (siteMap : Equiv.Perm Site)
    (B : ℝ) (v : Velocity Site) :
    kinetic B (pullVelocity siteMap v) = kinetic B v := by
  unfold kinetic pullVelocity
  have hp : (∑ i : Site, density (v.psiDot (siteMap i))) =
      ∑ i : Site, density (v.psiDot i) := by
    apply Fintype.sum_equiv siteMap
    intro i
    rfl
  have hc : (∑ i : Site, density (v.chiDot (siteMap i))) =
      ∑ i : Site, density (v.chiDot i) := by
    apply Fintype.sum_equiv siteMap
    intro i
    rfl
  rw [hp, hc]

theorem action_invariant [Fintype Site] [Fintype Edge] (bond : Edge → Bond Site)
    (sym : BondAutomorphism bond) (a B : ℝ)
    (q : State Site) (v : Velocity Site) :
    substrateLagrangian a B (pullState sym.siteMap q)
      (pullVelocity sym.siteMap v) bond =
    substrateLagrangian a B q v bond := by
  simp [substrateLagrangian, kinetic_invariant, potential_invariant bond sym]

theorem hamiltonian_invariant [Fintype Site] [Fintype Edge] (bond : Edge → Bond Site)
    (sym : BondAutomorphism bond) (a B : ℝ)
    (q : State Site) (v : Velocity Site) :
    substrateHamiltonian a B (pullState sym.siteMap q)
      (pullVelocity sym.siteMap v) bond =
    substrateHamiltonian a B q v bond := by
  simp [substrateHamiltonian, kinetic_invariant, potential_invariant bond sym]

end
end LeanWeakForce
