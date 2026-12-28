import LeanWeakForceDerivation.OccupiedRadialCoupling

/-! The occupied Ψ channel and its live χ partner form an exact invariant
native sector. This is a closure result, not localization or an electron. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site : Type}

/-- The native force cannot excite the empty matter polarization or an
orthogonal χ polarization from the occupied Ψ–χ axis sector. -/
theorem occupied_axis_force_shape (g : C19Lattice Site)
    (a c : Site → ℂ) (i : Site) :
    (vectorForce g (occupiedAxisLayer a c) i).1 1 = 0 ∧
    (vectorForce g (occupiedAxisLayer a c) i).1 2 = 0 ∧
    (vectorForce g (occupiedAxisLayer a c) i).2 0 = 0 ∧
    (vectorForce g (occupiedAxisLayer a c) i).2 1 = 0 := by
  have heq : occupiedAxisLayer a c =
      planarMatterLayer a (fun _ => 0) c := by
    funext j
    apply Prod.ext <;> funext k <;> fin_cases k <;>
      simp [occupiedAxisLayer, planarMatterLayer]
  rw [heq, planar_force_exact]
  constructor
  · simp [planarMatterLayer, planarPsiForce, spectralRulerForce]
  constructor
  · simp [planarMatterLayer]
  constructor
  · simp [planarMatterLayer]
  · simp [planarMatterLayer]

/-- Once two committed layers lie in the Ψ–χ axis sector, one full
synchronous V3.7 step remains in that sector with χ live. -/
theorem occupied_axis_step_shape [Fintype Site]
    (g : C19Lattice Site) (h : ℝ)
    (a₀ c₀ a c : Site → ℂ) (i : Site) :
    let next := vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (occupiedAxisLayer a₀ c₀))
      (stateOfLayer (occupiedAxisLayer a c)))
    (next i).1 1 = 0 ∧ (next i).1 2 = 0 ∧
    (next i).2 0 = 0 ∧ (next i).2 1 = 0 := by
  dsimp only
  rw [native_vector_step, vectorLayer_stateOfLayer,
    vectorLayer_stateOfLayer]
  obtain ⟨hpsi1, hpsi2, hchi0, hchi1⟩ :=
    occupied_axis_force_shape g a c i
  constructor
  · simp [occupiedAxisLayer, hpsi1, Pi.add_apply, Pi.sub_apply,
      Matrix.vecHead, Matrix.vecTail]
  constructor
  · simp [occupiedAxisLayer, hpsi2, Pi.add_apply, Pi.sub_apply,
      Matrix.vecHead, Matrix.vecTail]
  constructor
  · simp [occupiedAxisLayer, hchi0, Pi.add_apply, Pi.sub_apply,
      Matrix.vecHead, Matrix.vecTail]
  · simp [occupiedAxisLayer, hchi1, Pi.add_apply, Pi.sub_apply,
      Matrix.vecHead, Matrix.vecTail]

def IsOccupiedAxis (q : State Site) : Prop :=
  ∃ a c : Site → ℂ, q = stateOfLayer (occupiedAxisLayer a c)

theorem axis_layer_of_shape (q : VectorLayer Site)
    (hq : ∀ i, (q i).1 1 = 0 ∧ (q i).1 2 = 0 ∧
      (q i).2 0 = 0 ∧ (q i).2 1 = 0) :
    q = occupiedAxisLayer (fun i => (q i).1 0)
      (fun i => (q i).2 2) := by
  funext i
  obtain ⟨hp1, hp2, hc0, hc1⟩ := hq i
  apply Prod.ext <;> funext k <;> fin_cases k <;>
    simp [occupiedAxisLayer, hp1, hp2, hc0, hc1]

/-- Exact one-step closure of both occupied fields, from arbitrary spatial
profiles in both committed layers. -/
theorem occupied_axis_step_closed [Fintype Site]
    (g : C19Lattice Site) (h : ℝ) (old now : State Site)
    (ho : IsOccupiedAxis old) (hn : IsOccupiedAxis now) :
    IsOccupiedAxis (LeanGauge.advance h (c19Bond g) old now) := by
  obtain ⟨a₀, c₀, rfl⟩ := ho
  obtain ⟨a, c, rfl⟩ := hn
  let q := vectorLayer (LeanGauge.advance h (c19Bond g)
    (stateOfLayer (occupiedAxisLayer a₀ c₀))
    (stateOfLayer (occupiedAxisLayer a c)))
  refine ⟨fun i => (q i).1 0, fun i => (q i).2 2, ?_⟩
  calc
    _ = stateOfLayer q := (stateOfLayer_vectorLayer _).symm
    _ = stateOfLayer (occupiedAxisLayer (fun i => (q i).1 0)
        (fun i => (q i).2 2)) := by
      congr 1
      exact axis_layer_of_shape q
        (occupied_axis_step_shape g h a₀ c₀ a c)

/-- The paired committed states let us state sector preservation at any
finite number of native updates, with no held χ background. -/
def occupiedAxisOrbit [Fintype Site] (g : C19Lattice Site) (h : ℝ)
    (old now : State Site) : ℕ → State Site × State Site
  | 0 => (old, now)
  | n + 1 =>
      let p := occupiedAxisOrbit g h old now n
      (p.2, LeanGauge.advance h (c19Bond g) p.1 p.2)

theorem occupied_axis_all_layers [Fintype Site]
    (g : C19Lattice Site) (h : ℝ) (old now : State Site)
    (ho : IsOccupiedAxis old) (hn : IsOccupiedAxis now) (n : ℕ) :
    IsOccupiedAxis (occupiedAxisOrbit g h old now n).1 ∧
    IsOccupiedAxis (occupiedAxisOrbit g h old now n).2 := by
  induction n with
  | zero => exact ⟨ho, hn⟩
  | succ n ih =>
      change IsOccupiedAxis (occupiedAxisOrbit g h old now n).2 ∧
        IsOccupiedAxis (LeanGauge.advance h (c19Bond g)
          (occupiedAxisOrbit g h old now n).1
          (occupiedAxisOrbit g h old now n).2)
      exact ⟨ih.2, occupied_axis_step_closed g h _ _ ih.1 ih.2⟩

end
end LeanWeakForce
