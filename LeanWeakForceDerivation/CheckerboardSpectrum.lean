import LeanWeakForceDerivation.OccupiedExteriorBalance

/-! C19 geometry check for alternating backgrounds. These are native
stencil identities, not stability or localized-electron theorems. -/

namespace LeanWeakForce

open LeanDirac

noncomputable section

/-- The exact C19 transport symbol in the Cartesian cosine chart. -/
theorem c19_checkerboard_cartesian (k : LatticeMomentum) :
    c19TransportSymbol k =
      48 - 8 * (Real.cos (k 0) + Real.cos (k 1) + Real.cos (k 2) +
        Real.cos (k 0) * Real.cos (k 1) +
        Real.cos (k 0) * Real.cos (k 2) +
        Real.cos (k 1) * Real.cos (k 2)) := by
  simp only [c19TransportSymbol, c19Character,
    normSq_one_sub_exp_I, c19PhaseAngle, Fin.sum_univ_ofNat]
  norm_num [c19Weight, c19Coord, Real.cos_add, Real.cos_sub, Real.cos_neg]
  ring

/-- Alternating along all three axes has C19 symbol 48. Edge bonds join
sites of the same parity, so they do not increase this value. -/
theorem c19_three_axis_checkerboard_symbol :
    c19TransportSymbol ![Real.pi, Real.pi, Real.pi] = 48 := by
  rw [c19_checkerboard_cartesian]
  norm_num

/-- Alternating along two axes and remaining uniform along the third
has the larger C19 symbol 64. -/
theorem c19_two_axis_checkerboard_symbol :
    c19TransportSymbol ![Real.pi, Real.pi, 0] = 64 := by
  rw [c19_checkerboard_cartesian]
  norm_num

/-- A longitudinal carrier pitch shifts the two-axis alternating branch. -/
theorem c19_two_axis_carrier_sideband (θ : ℝ) :
    c19TransportSymbol ![Real.pi + θ, Real.pi, 0] =
      56 + 8 * Real.cos θ := by
  rw [c19_checkerboard_cartesian]
  simp [Real.cos_add]
  ring

/-- The corresponding three-axis alternating branch moves oppositely. -/
theorem c19_three_axis_carrier_sideband (θ : ℝ) :
    c19TransportSymbol ![Real.pi + θ, Real.pi, Real.pi] =
      56 - 8 * Real.cos θ := by
  rw [c19_checkerboard_cartesian]
  simp [Real.cos_add]
  ring

end
end LeanWeakForce
