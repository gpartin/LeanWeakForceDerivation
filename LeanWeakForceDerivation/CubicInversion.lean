import LeanWeakForceDerivation.NativeParity

/-! The actual periodic C19 inversion, including all 18 directed edges. -/

namespace LeanWeakForce

open LeanDirac

noncomputable section

def invertSite (L : ℕ) (i : PeriodicCubicSite L) : PeriodicCubicSite L :=
  fun a => -i a

theorem invertSite_involutive (L : ℕ) : Function.Involutive (invertSite L) := by
  intro i
  funext a
  simp [invertSite]

def siteInversion (L : ℕ) : Equiv.Perm (PeriodicCubicSite L) :=
  Function.Involutive.toPerm (invertSite L) (invertSite_involutive L)

theorem invert_neighbor (L : ℕ) (i : PeriodicCubicSite L)
    (n : C19Neighbor) :
    invertSite L (periodicC19Neighbor L i n) =
      periodicC19Neighbor L (invertSite L i) (c19Reverse n) := by
  funext a
  simp [invertSite, periodicC19Neighbor, c19_reverse_coord, add_comm]

def invertEdge (L : ℕ) (e : C19Edge (PeriodicCubicSite L)) :
    C19Edge (PeriodicCubicSite L) :=
  (invertSite L e.1, c19Reverse e.2)

theorem invertEdge_involutive (L : ℕ) : Function.Involutive (invertEdge L) := by
  rintro ⟨i, n⟩
  simp [invertEdge, c19_reverse_involutive]
  exact invertSite_involutive L i

def edgeInversion (L : ℕ) : Equiv.Perm (C19Edge (PeriodicCubicSite L)) :=
  Function.Involutive.toPerm (invertEdge L) (invertEdge_involutive L)

/-- The concrete C19 spatial inversion preserves every directed bond and its face/edge weight. -/
def cubicInversion (L : ℕ) :
    BondAutomorphism (c19Bond (periodicC19Geometry L)) where
  siteMap := siteInversion L
  edgeMap := edgeInversion L
  source := by
    rintro ⟨i, n⟩
    rfl
  target := by
    rintro ⟨i, n⟩
    exact (invert_neighbor L i n).symm
  weight := by
    rintro ⟨i, n⟩
    exact c19_reverse_weight n

theorem periodic_action_invariant (L : ℕ) [NeZero L]
    (q : State (PeriodicCubicSite L)) (v : Velocity (PeriodicCubicSite L)) :
    substrateC19Lagrangian chi0 chiKineticNormalization
      (pullState (siteInversion L) q) (pullVelocity (siteInversion L) v)
      (periodicC19Geometry L) =
    substrateC19Lagrangian chi0 chiKineticNormalization q v
      (periodicC19Geometry L) := by
  exact action_invariant (c19Bond (periodicC19Geometry L))
    (cubicInversion L) chi0 chiKineticNormalization q v

theorem periodic_hamiltonian_invariant (L : ℕ) [NeZero L]
    (q : State (PeriodicCubicSite L)) (v : Velocity (PeriodicCubicSite L)) :
    substrateC19Hamiltonian chi0 chiKineticNormalization
      (pullState (siteInversion L) q) (pullVelocity (siteInversion L) v)
      (periodicC19Geometry L) =
    substrateC19Hamiltonian chi0 chiKineticNormalization q v
      (periodicC19Geometry L) := by
  exact hamiltonian_invariant (c19Bond (periodicC19Geometry L))
    (cubicInversion L) chi0 chiKineticNormalization q v

end
end LeanWeakForce
