import LeanWeakForceDerivation.CheckerboardSpectrum

/-! Force-side C19 Fourier response for checkerboard perturbations.
This is the spatial input to the full occupied Ψ–χ tangent, not a
Floquet stability certificate. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

/-- Every actual periodic C19 Fourier character is an eigenfield of the
native spatial force, with the bond-energy symbol as its eigenvalue. -/
theorem spectralRulerForce_periodic_mode
    {L : ℕ} [NeZero L] {p : LatticeMomentum}
    (mode : PeriodicC19FourierMode L p)
    (i : PeriodicCubicSite L) :
    spectralRulerForce (periodicC19Geometry L) mode.character i =
      -(c19TransportSymbol p : ℝ) • mode.character i := by
  unfold spectralRulerForce
  simp only [periodicC19Geometry, mode.neighbor_character]
  calc
    (∑ n : C19Neighbor,
        (2 * c19Weight n : ℝ) •
          (mode.character i * c19Character p n - mode.character i)) =
        mode.character i *
          (∑ n : C19Neighbor,
            ((2 * c19Weight n : ℝ) : ℂ) * (c19Character p n - 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      simp only [Complex.real_smul]
      push_cast
      ring
    _ = -(c19TransportSymbol p : ℝ) • mode.character i := by
      have hs := c19_complex_difference_is_transport_symbol p
      have hs' :
          (∑ n : C19Neighbor,
            ((2 * c19Weight n : ℝ) : ℂ) * (c19Character p n - 1)) =
            -(c19TransportSymbol p : ℂ) := by
        calc
          _ = -(2 * ∑ n : C19Neighbor,
              (c19Weight n : ℂ) * (1 - c19Character p n)) := by
            rw [Finset.mul_sum]
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro n _
            push_cast
            ring
          _ = _ := by rw [hs]
      rw [hs']
      simp [Complex.real_smul]
      ring

private def longitudinalMomentum (θ : ℝ) : LatticeMomentum :=
  ![θ, 0, 0]

/-- The two-axis checkerboard on the occupied carrier has this exact
shifted regulator symbol. -/
theorem two_axis_occupied_sideband_symbol (θ : ℝ) :
    c19TransportSymbol
      (fun axis => ![Real.pi, Real.pi, 0] axis - longitudinalMomentum θ axis) =
        56 + 8 * Real.cos θ := by
  have hv : (fun axis => ![Real.pi, Real.pi, 0] axis -
      longitudinalMomentum θ axis) = ![Real.pi - θ, Real.pi, 0] := by
    funext axis
    fin_cases axis <;> simp [longitudinalMomentum]
  rw [hv, c19_checkerboard_cartesian]
  simp [Real.cos_sub]
  ring

/-- The three-axis checkerboard shifts in the opposite direction. -/
theorem three_axis_occupied_sideband_symbol (θ : ℝ) :
    c19TransportSymbol
      (fun axis => ![Real.pi, Real.pi, Real.pi] axis -
        longitudinalMomentum θ axis) = 56 - 8 * Real.cos θ := by
  have hv : (fun axis => ![Real.pi, Real.pi, Real.pi] axis -
      longitudinalMomentum θ axis) = ![Real.pi - θ, Real.pi, Real.pi] := by
    funext axis
    fin_cases axis <;> simp [longitudinalMomentum]
  rw [hv, c19_checkerboard_cartesian]
  simp [Real.cos_sub]
  ring

private theorem character_minus_longitudinal
    (p : LatticeMomentum) (θ : ℝ) (d : C19Neighbor) :
    c19Character (fun axis => p axis - longitudinalMomentum θ axis) d =
      c19Character p d *
        Complex.exp (-Complex.I * (θ : ℂ) * (c19Coord 0 d : ℤ)) := by
  have hphase : c19PhaseAngle
      (fun axis => p axis - longitudinalMomentum θ axis) d =
      c19PhaseAngle p d - θ * (c19Coord 0 d : ℝ) := by
    simp [c19PhaseAngle, longitudinalMomentum, Fin.sum_univ_three]
    ring
  unfold c19Character
  rw [hphase]
  push_cast
  rw [show Complex.I *
      ((c19PhaseAngle p d : ℂ) - (θ : ℂ) * (c19Coord 0 d : ℤ)) =
      Complex.I * (c19PhaseAngle p d : ℂ) +
        (-Complex.I * (θ : ℂ) * (c19Coord 0 d : ℤ)) by ring]
  rw [Complex.exp_add]

private theorem spectralRulerForce_of_neighbor_character
    {L : ℕ} [NeZero L] (p : LatticeMomentum)
    (f : PeriodicCubicSite L → ℂ)
    (hf : ∀ i d, f (periodicC19Neighbor L i d) =
      f i * c19Character p d) (i : PeriodicCubicSite L) :
    spectralRulerForce (periodicC19Geometry L) f i =
      -(c19TransportSymbol p : ℝ) • f i := by
  unfold spectralRulerForce
  simp only [periodicC19Geometry, hf]
  calc
    (∑ d : C19Neighbor,
        (2 * c19Weight d : ℝ) • (f i * c19Character p d - f i)) =
        f i * (∑ d : C19Neighbor,
          ((2 * c19Weight d : ℝ) : ℂ) * (c19Character p d - 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      simp only [Complex.real_smul]
      push_cast
      ring
    _ = -(c19TransportSymbol p : ℝ) • f i := by
      have hs := c19_complex_difference_is_transport_symbol p
      have hs' :
          (∑ d : C19Neighbor,
            ((2 * c19Weight d : ℝ) : ℂ) * (c19Character p d - 1)) =
            -(c19TransportSymbol p : ℂ) := by
        calc
          _ = -(2 * ∑ d : C19Neighbor,
              (c19Weight d : ℂ) * (1 - c19Character p d)) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro d _
            push_cast
            ring
          _ = _ := by rw [hs]
      rw [hs']
      simp [Complex.real_smul]
      ring

/-- Multiplying the occupied χ carrier by any genuine periodic mode
shifts its momentum by the carrier pitch. This discharges the sideband
assumption in the reciprocal χ-force block. -/
theorem occupied_chi_sideband_force
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    {p : LatticeMomentum} (mode : PeriodicC19FourierMode L p)
    (i : PeriodicCubicSite L) :
    let c := occupiedTwoChiAmplitudes L h n 2
    spectralRulerForce (periodicC19Geometry L)
        (fun j => c j * mode.character j) i =
      -(c19TransportSymbol
        (fun axis => p axis - longitudinalMomentum (axisAngle L) axis) : ℝ) •
        (c i * mode.character i) := by
  dsimp only
  apply spectralRulerForce_of_neighbor_character
  intro j d
  have hc : occupiedTwoChiAmplitudes L h n 2
      (periodicC19Neighbor L j d) =
      occupiedTwoChiAmplitudes L h n 2 j *
        Complex.exp (-Complex.I * (axisAngle L : ℂ) *
          (c19Coord 0 d : ℤ)) := by
    simp only [occupiedTwoChiAmplitudes, axisWave_neighbor, star_mul]
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
    ring
  rw [hc, mode.neighbor_character]
  rw [character_minus_longitudinal]
  ring

private theorem two_axis_mode_momentum :
    periodicQuantizedMomentum 2 ![(1 : ZMod 2), 1, 0] =
      ![Real.pi, Real.pi, 0] := by
  funext axis
  fin_cases axis <;>
    norm_num [periodicQuantizedMomentum, ZMod.val_one_eq_one_mod]

private theorem three_axis_mode_momentum :
    periodicQuantizedMomentum 2 ![(1 : ZMod 2), 1, 1] =
      ![Real.pi, Real.pi, Real.pi] := by
  funext axis
  fin_cases axis <;>
    norm_num [periodicQuantizedMomentum, ZMod.val_one_eq_one_mod]

/-- The actual two-axis checkerboard character on the periodic C19 cube
has native spatial-force eigenvalue negative 64. -/
theorem two_axis_checkerboard_native_force (i : PeriodicCubicSite 2) :
    spectralRulerForce (periodicC19Geometry 2)
      (periodicC19QuantizedMode 2 ![(1 : ZMod 2), 1, 0]).character i =
      (-64 : ℝ) •
        (periodicC19QuantizedMode 2 ![(1 : ZMod 2), 1, 0]).character i := by
  have hs : c19TransportSymbol
      (periodicQuantizedMomentum 2 ![(1 : ZMod 2), 1, 0]) = 64 := by
    rw [two_axis_mode_momentum, c19_two_axis_checkerboard_symbol]
  simpa [hs] using spectralRulerForce_periodic_mode
    (periodicC19QuantizedMode 2 ![(1 : ZMod 2), 1, 0]) i

/-- The actual three-axis checkerboard character has eigenvalue negative 48. -/
theorem three_axis_checkerboard_native_force (i : PeriodicCubicSite 2) :
    spectralRulerForce (periodicC19Geometry 2)
      (periodicC19QuantizedMode 2 ![(1 : ZMod 2), 1, 1]).character i =
      (-48 : ℝ) •
        (periodicC19QuantizedMode 2 ![(1 : ZMod 2), 1, 1]).character i := by
  have hs : c19TransportSymbol
      (periodicQuantizedMomentum 2 ![(1 : ZMod 2), 1, 1]) = 48 := by
    rw [three_axis_mode_momentum, c19_three_axis_checkerboard_symbol]
  simpa [hs] using spectralRulerForce_periodic_mode
    (periodicC19QuantizedMode 2 ![(1 : ZMod 2), 1, 1]) i

variable {Site : Type}

private theorem spectralRulerForce_const_mul (g : C19Lattice Site)
    (s : Site → ℂ) (z : ℂ) (i : Site) :
    spectralRulerForce g (fun j => z * s j) i =
      z * spectralRulerForce g s i := by
  unfold spectralRulerForce
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Complex.real_smul]
  ring

def checkerboardDressedDirection (a c s : Site → ℂ)
    (x y : ℂ) : VectorLayer Site :=
  occupiedDressedDirection (fun i => a i * s i * x)
    (fun i => c i * s i * y)

private theorem checkerboard_area_mode (a c s : Site → ℂ)
    (x y K : ℂ) (hca : ∀ j, c j * a j = K) :
    (fun j => c j * s j * y) * a + c * (fun j => a j * s j * x) =
      (fun j => (K * (x + y)) * s j) := by
  funext j
  simp only [Pi.add_apply, Pi.mul_apply, ← hca j]
  ring

private theorem spectralRulerForce_const (g : C19Lattice Site)
    (K : ℂ) (i : Site) :
    spectralRulerForce g (fun _ => K) i = 0 := by
  simp [spectralRulerForce]

/-- The occupied background's wedge perturbation combines matter and χ
checkerboard amplitudes. Neither channel can be omitted. -/
theorem checkerboard_dressed_channel (a c s : Site → ℂ)
    (x y : ℂ) (i : Site) :
    fullChannelTangent (occupiedAxisLayer a c)
      (checkerboardDressedDirection a c s x y) i =
      (![0, -(c i * a i * s i * (x + y)), 0],
       ![0, 0, c i * s i * y]) := by
  unfold checkerboardDressedDirection
  rw [occupied_dressed_channel_shape]
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [occupiedDressedDirection] <;> ring

/-- On an occupied carrier whose wedge is spatially constant, a
checkerboard mode couples to the carrier-shifted χ sideband. The two
eigenvalue hypotheses are for the actual C19 stencil, not fitted forces. -/
theorem checkerboard_dressed_stencil (g : C19Lattice Site)
    (a c s : Site → ℂ) (x y K : ℂ) (D E : ℝ) (i : Site)
    (hca : ∀ j, c j * a j = K)
    (hs : spectralRulerForce g s i = -(D : ℝ) • s i)
    (hcs : spectralRulerForce g (fun j => c j * s j) i =
      -(E : ℝ) • (c i * s i)) :
    vectorStencil g (fullChannelTangent (occupiedAxisLayer a c)
      (checkerboardDressedDirection a c s x y)) i =
      (![0, D * K * s i * (x + y), 0],
       ![0, 0, -(E : ℝ) • (c i * s i * y)]) := by
  unfold checkerboardDressedDirection
  rw [occupied_dressed_stencil_shape]
  rw [checkerboard_area_mode a c s x y K hca]
  rw [spectralRulerForce_const_mul, hs]
  have hscale : spectralRulerForce g (fun j => c j * s j * y) i =
      y * spectralRulerForce g (fun j => c j * s j) i := by
    convert spectralRulerForce_const_mul g (fun j => c j * s j) y i using 1 <;>
      congr 1 <;> funext j <;> ring
  rw [hscale, hcs]
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [Complex.real_smul] <;> ring

/-- The complete matter-force coefficient of the coupled checkerboard
direction. The local real-pair terms and the reciprocal area term remain
explicit, so no stabilizing cancellation is presumed. -/
theorem checkerboard_dressed_matter_force (g : C19Lattice Site)
    (a c s : Site → ℂ) (x y K : ℂ) (D : ℝ) (i : Site)
    (hca : ∀ j, c j * a j = K)
    (hs : spectralRulerForce g s i = -(D : ℝ) • s i) :
    (fullForceTangent g (occupiedAxisLayer a c)
      (checkerboardDressedDirection a c s x y) i).1 0 =
      -(((2 * c3RealPair ![0, 0, c i] ![0, 0, c i * s i * y] +
          2 * c3RealPair ![a i, 0, 0] ![a i * s i * x, 0, 0] : ℝ) : ℂ) * a i) -
      (((Complex.normSq (c i) + Complex.normSq (a i) : ℝ) : ℂ) *
        (a i * s i * x)) -
      star (c i) * (D * K * s i * (x + y)) / 361 := by
  unfold checkerboardDressedDirection
  rw [occupied_dressed_matter_force]
  have hproduct : c * a = (fun _ => K) := by
    funext j
    simpa [Pi.mul_apply] using hca j
  rw [hproduct, spectralRulerForce_const]
  rw [checkerboard_area_mode a c s x y K hca]
  rw [spectralRulerForce_const_mul, hs]
  simp [Complex.real_smul]
  ring

/-- The complete reciprocal χ-force coefficient of the same coupled
checkerboard direction, including the χ spring sideband. -/
theorem checkerboard_dressed_chi_force (g : C19Lattice Site)
    (a c s : Site → ℂ) (x y K : ℂ) (D E : ℝ) (i : Site)
    (hca : ∀ j, c j * a j = K)
    (hs : spectralRulerForce g s i = -(D : ℝ) • s i)
    (hcs : spectralRulerForce g (fun j => c j * s j) i =
      -(E : ℝ) • (c i * s i)) :
    (fullForceTangent g (occupiedAxisLayer a c)
      (checkerboardDressedDirection a c s x y) i).2 2 =
      -(((2 * c3RealPair ![a i, 0, 0] ![a i * s i * x, 0, 0] +
          wellSlope (Complex.normSq (c i)) *
            (2 * c3RealPair ![0, 0, c i] ![0, 0, c i * s i * y]) : ℝ) : ℂ) * c i) -
      (((Complex.normSq (a i) +
          calibrationWell (Complex.normSq (c i)) : ℝ) : ℂ) *
        (c i * s i * y)) -
      (E : ℝ) • (c i * s i * y) -
      star (a i) * (D * K * s i * (x + y)) / 361 := by
  unfold checkerboardDressedDirection
  rw [occupied_dressed_chi_force]
  have hproduct : c * a = (fun _ => K) := by
    funext j
    simpa [Pi.mul_apply] using hca j
  rw [hproduct, spectralRulerForce_const]
  rw [checkerboard_area_mode a c s x y K hca]
  rw [spectralRulerForce_const_mul, hs]
  have hscale : spectralRulerForce g (fun j => c j * s j * y) i =
      y * spectralRulerForce g (fun j => c j * s j) i := by
    convert spectralRulerForce_const_mul g (fun j => c j * s j) y i using 1 <;>
      congr 1 <;> funext j <;> ring
  rw [hscale, hcs]
  simp [Complex.real_smul]
  ring

def occupiedCheckerboardProduct (L : ℕ) [NeZero L]
    (h : ℝ) (n : ℕ) : ℂ :=
  clockAmplitude 361 h (twoChiReferenceRate 1 (0 + 361)
      (axisStencilRate (axisAngle L))) n *
    clockAmplitude 1 h (twoChiPsiRate 1 (0 + 361) 0
      (axisStencilRate (2 * axisAngle L))) n

private theorem occupied_checkerboard_product (L : ℕ) [NeZero L]
    (h : ℝ) (n : ℕ) (i : PeriodicCubicSite L) :
    occupiedTwoChiAmplitudes L h n 2 i *
      occupiedTwoChiAmplitudes L h n 0 i =
      occupiedCheckerboardProduct L h n := by
  have hp := congrFun (occupied_axis_product_constant L h n) i
  simpa [Pi.mul_apply, occupiedCheckerboardProduct] using hp

/-- The matter half of the coupled checkerboard force is applied to the
same exact occupied wave used by the weak-force derivation. This is a
linearized force identity, not an eigenvalue or stability assertion. -/
theorem occupied_periodic_mode_matter_block
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    {p : LatticeMomentum} (mode : PeriodicC19FourierMode L p)
    (x y : ℂ) (i : PeriodicCubicSite L) :
    let a := occupiedTwoChiAmplitudes L h n 0
    let c := occupiedTwoChiAmplitudes L h n 2
    let s := mode.character
    let K := occupiedCheckerboardProduct L h n
    (fullForceTangent (periodicC19Geometry L)
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (checkerboardDressedDirection a c s x y) i).1 0 =
      -(((2 * c3RealPair ![0, 0, c i] ![0, 0, c i * s i * y] +
          2 * c3RealPair ![a i, 0, 0] ![a i * s i * x, 0, 0] : ℝ) : ℂ) * a i) -
      (((Complex.normSq (c i) + Complex.normSq (a i) : ℝ) : ℂ) *
        (a i * s i * x)) -
      star (c i) * (c19TransportSymbol p * K * s i * (x + y)) / 361 := by
  dsimp only
  rw [occupied_wave_axis_layer]
  apply checkerboard_dressed_matter_force
  · intro j
    exact occupied_checkerboard_product L h n j
  · exact spectralRulerForce_periodic_mode mode i

/-- The regulator half uses the carrier-shifted χ sideband eigenvalue
derived from the actual occupied carrier and periodic Fourier character. -/
theorem occupied_periodic_mode_chi_block
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    {p : LatticeMomentum} (mode : PeriodicC19FourierMode L p)
    (x y : ℂ) (i : PeriodicCubicSite L) :
    let a := occupiedTwoChiAmplitudes L h n 0
    let c := occupiedTwoChiAmplitudes L h n 2
    let s := mode.character
    let K := occupiedCheckerboardProduct L h n
    (fullForceTangent (periodicC19Geometry L)
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (checkerboardDressedDirection a c s x y) i).2 2 =
      -(((2 * c3RealPair ![a i, 0, 0] ![a i * s i * x, 0, 0] +
          wellSlope (Complex.normSq (c i)) *
            (2 * c3RealPair ![0, 0, c i] ![0, 0, c i * s i * y]) : ℝ) : ℂ) * c i) -
      (((Complex.normSq (a i) +
          calibrationWell (Complex.normSq (c i)) : ℝ) : ℂ) *
        (c i * s i * y)) -
      (c19TransportSymbol
        (fun axis => p axis - longitudinalMomentum (axisAngle L) axis) : ℝ) •
        (c i * s i * y) -
      star (a i) * (c19TransportSymbol p * K * s i * (x + y)) / 361 := by
  dsimp only
  rw [occupied_wave_axis_layer]
  apply checkerboard_dressed_chi_force
  · intro j
    exact occupied_checkerboard_product L h n j
  · exact spectralRulerForce_periodic_mode mode i
  · exact occupied_chi_sideband_force L h n mode i

end
end LeanWeakForce
