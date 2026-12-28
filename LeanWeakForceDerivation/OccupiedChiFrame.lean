import LeanWeakForceDerivation.OccupiedSpinBridge

/-! Exact coordinate algebra for a χ-following frame in the real tilted plane.
The frame is a readout of the existing fields. No force is added. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site : Type}

def chiFrameSide (p q u v : ℂ) : ℂ := -q * u + p * v
def chiFrameAxis (p q u v : ℂ) : ℂ := p * u + q * v
def chiFrameDot (p q p' q' : ℂ) : ℂ := p * p' + q * q'
def chiFrameCross (p q p' q' : ℂ) : ℂ := p * q' - q * p'

/-- With a unit real χ direction (a special case of this algebraic
normalization), the frame coordinates recover both matter components. -/
theorem chi_frame_inverse (p q u v : ℂ) (hnorm : p ^ 2 + q ^ 2 = 1) :
    -q * chiFrameSide p q u v + p * chiFrameAxis p q u v = u ∧
      p * chiFrameSide p q u v + q * chiFrameAxis p q u v = v := by
  constructor
  · calc
      -q * chiFrameSide p q u v + p * chiFrameAxis p q u v =
          (p ^ 2 + q ^ 2) * u := by unfold chiFrameSide chiFrameAxis; ring
      _ = u := by rw [hnorm]; ring
  · calc
      p * chiFrameSide p q u v + q * chiFrameAxis p q u v =
          (p ^ 2 + q ^ 2) * v := by unfold chiFrameSide chiFrameAxis; ring
      _ = v := by rw [hnorm]; ring

/-- The exact relative frame between neighboring cubes. The cross term
mixes transverse and longitudinal matter whenever χ turns in space. -/
theorem chi_frame_side_neighbor (p q p' q' u v : ℂ)
    (hnorm : p' ^ 2 + q' ^ 2 = 1) :
    chiFrameSide p q u v =
      chiFrameDot p q p' q' * chiFrameSide p' q' u v +
      chiFrameCross p q p' q' * chiFrameAxis p' q' u v := by
  calc
    chiFrameSide p q u v = (p' ^ 2 + q' ^ 2) * chiFrameSide p q u v := by
      rw [hnorm]; ring
    _ = chiFrameDot p q p' q' * chiFrameSide p' q' u v +
        chiFrameCross p q p' q' * chiFrameAxis p' q' u v := by
      unfold chiFrameSide chiFrameAxis chiFrameDot chiFrameCross
      ring

theorem chi_frame_axis_neighbor (p q p' q' u v : ℂ)
    (hnorm : p' ^ 2 + q' ^ 2 = 1) :
    chiFrameAxis p q u v =
      -chiFrameCross p q p' q' * chiFrameSide p' q' u v +
      chiFrameDot p q p' q' * chiFrameAxis p' q' u v := by
  calc
    chiFrameAxis p q u v = (p' ^ 2 + q' ^ 2) * chiFrameAxis p q u v := by
      rw [hnorm]; ring
    _ = -chiFrameCross p q p' q' * chiFrameSide p' q' u v +
        chiFrameDot p q p' q' * chiFrameAxis p' q' u v := by
      unfold chiFrameSide chiFrameAxis chiFrameDot chiFrameCross
      ring

private theorem chi_frame_weighted_stencil
    {Label : Type} (links : Finset Label) (endpoint : Label → Site)
    (weight : Label → ℂ) (p q u v : Site → ℂ) (i : Site)
    (hnorm : ∀ j, p j ^ 2 + q j ^ 2 = 1) :
    chiFrameSide (p i) (q i)
      (∑ n ∈ links, weight n * (u (endpoint n) - u i))
      (∑ n ∈ links, weight n * (v (endpoint n) - v i)) =
    ∑ n ∈ links, weight n *
      (chiFrameDot (p i) (q i) (p (endpoint n)) (q (endpoint n)) *
          chiFrameSide (p (endpoint n)) (q (endpoint n))
            (u (endpoint n)) (v (endpoint n)) +
        chiFrameCross (p i) (q i) (p (endpoint n)) (q (endpoint n)) *
          chiFrameAxis (p (endpoint n)) (q (endpoint n))
            (u (endpoint n)) (v (endpoint n)) -
        chiFrameSide (p i) (q i) (u i) (v i)) := by
  calc
    chiFrameSide (p i) (q i)
      (∑ n ∈ links, weight n * (u (endpoint n) - u i))
      (∑ n ∈ links, weight n * (v (endpoint n) - v i)) =
        ∑ n ∈ links, weight n *
          (chiFrameSide (p i) (q i) (u (endpoint n)) (v (endpoint n)) -
           chiFrameSide (p i) (q i) (u i) (v i)) := by
      simp [chiFrameSide, Finset.mul_sum, Finset.sum_add_distrib,
        mul_sub, mul_add]
      simp [mul_left_comm]
      abel
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      rw [chi_frame_side_neighbor (p i) (q i)
        (p (endpoint n)) (q (endpoint n))
        (u (endpoint n)) (v (endpoint n)) (hnorm (endpoint n))]

/-- The actual C19 weighted stencil in the χ-following frame retains
the neighboring frame's longitudinal amplitude whenever directions differ. -/
theorem chi_frame_c19_stencil (g : C19Lattice Site)
    (p q u v : Site → ℂ) (i : Site)
    (hnorm : ∀ j, p j ^ 2 + q j ^ 2 = 1) :
    chiFrameSide (p i) (q i)
      (spectralRulerForce g u i) (spectralRulerForce g v i) =
    ∑ n : C19Neighbor, (2 * c19Weight n : ℝ) •
      (chiFrameDot (p i) (q i) (p (g.neighbor i n)) (q (g.neighbor i n)) *
          chiFrameSide (p (g.neighbor i n)) (q (g.neighbor i n))
            (u (g.neighbor i n)) (v (g.neighbor i n)) +
        chiFrameCross (p i) (q i) (p (g.neighbor i n)) (q (g.neighbor i n)) *
          chiFrameAxis (p (g.neighbor i n)) (q (g.neighbor i n))
            (u (g.neighbor i n)) (v (g.neighbor i n)) -
        chiFrameSide (p i) (q i) (u i) (v i)) := by
  simpa only [spectralRulerForce, Complex.real_smul] using
    (chi_frame_weighted_stencil (Finset.univ : Finset C19Neighbor)
      (g.neighbor i) (fun n => ((2 * c19Weight n : ℝ) : ℂ))
      p q u v i hnorm)

/-- When χ has one constant internal direction, there is no neighbor-frame
mixing. The transverse stencil is exactly the old fixed-frame stencil. -/
theorem chi_frame_c19_constant (g : C19Lattice Site)
    (p q : ℂ) (u v : Site → ℂ) (i : Site) :
    chiFrameSide p q (spectralRulerForce g u i)
      (spectralRulerForce g v i) =
      spectralRulerForce g (fun j => chiFrameSide p q (u j) (v j)) i := by
  simp [spectralRulerForce, chiFrameSide, Complex.real_smul,
    Finset.mul_sum, Finset.sum_add_distrib, mul_sub, mul_add,
    mul_left_comm]
  abel

theorem chi_frame_fixed_axis (u v : ℂ) :
    chiFrameSide 1 0 u v = v ∧ chiFrameAxis 1 0 u v = u := by
  simp [chiFrameSide, chiFrameAxis]

/-- Coordinate convention with χ along the original free Dirac axis 2.
A tilt into axis 0 rotates the first transverse direction, while the
second transverse direction remains the native component 1. -/
def axialChiFrameFirst (p q : ℂ) (u : C3) : ℂ :=
  p * u 0 - q * u 2

def axialChiFrameSecond (u : C3) : ℂ := u 1

theorem axial_chi_frame_free_limit (u : C3) :
    axialChiFrameFirst 1 0 u = u 0 ∧ axialChiFrameSecond u = u 1 := by
  simp [axialChiFrameFirst, axialChiFrameSecond]

/-- At the original axial χ orientation, the two explicit native rest
patterns retain precisely the two components used by the proved spin map. -/
theorem axial_free_spin_patterns (L : ℕ) [NeZero L]
    (i : PeriodicCubicSite L) :
    axialChiFrameFirst 1 0
        ((periodicNativeTangentState (periodicC19ZeroMode L) nativeRestDown.1).psi i) = 1 ∧
      axialChiFrameSecond
        ((periodicNativeTangentState (periodicC19ZeroMode L) nativeRestDown.1).psi i) = 0 ∧
      axialChiFrameFirst 1 0
        ((periodicNativeTangentState (periodicC19ZeroMode L) nativeRestUp.1).psi i) = 0 ∧
      axialChiFrameSecond
        ((periodicNativeTangentState (periodicC19ZeroMode L) nativeRestUp.1).psi i) = 1 := by
  have hd := native_rest_down_field L i
  have hu := native_rest_up_field L i
  simpa [axialChiFrameFirst, axialChiFrameSecond] using
    And.intro hd.1 (And.intro hd.2.1 (And.intro hu.1 hu.2.1))

/-- The checkerboard channel witness already carries a nonzero transverse
amplitude in its χ-following frame before the laboratory second channel
is created. Its second-channel creation alone cannot be called spin change. -/
theorem tilted_witness_initial_side_nonzero (i : PeriodicCubicSite 2) :
    chiFrameSide 19
      ((periodicC19QuantizedMode 2 ![(1 : ZMod 2), 1, 1]).character i)
      1 0 ≠ 0 := by
  let mode := periodicC19QuantizedMode 2 ![(1 : ZMod 2), 1, 1]
  have hc : mode.character i ≠ 0 := by
    intro hz
    have hn := mode.normSq_one i
    simp [hz] at hn
  simpa [chiFrameSide, mode] using (neg_ne_zero.mpr hc)

/-- The other laboratory matter-force component carries the same full
C19 wedge gradient, with the complementary χ coefficient. -/
theorem tilted_first_matter_force (g : C19Lattice Site)
    (a c d : Site → ℂ) (i : Site) :
    (vectorForce g (tiltedMatterLayer a c d) i).1 0 =
      (localForce (tiltedMatterLayer a c d i)).1 0 +
        star (d i) * spectralRulerForce g (d*a) i / 361 := by
  unfold vectorForce
  rw [tilted_stencil]
  simp [transportResponse, wedgeAdjoint, tiltedMatterLayer,
    c3ScaleReal, Matrix.vecHead, Matrix.vecTail]
  ring

/-- The complete matter force projected across χ. The apparent creation
of a laboratory channel is the response of an already occupied transverse
amplitude; the neighbor term remains explicit. -/
theorem tilted_chi_frame_side_force (g : C19Lattice Site)
    (a c d : Site → ℂ) (i : Site) :
    chiFrameSide (c i) (d i)
        ((vectorForce g (tiltedMatterLayer a c d) i).1 0)
        ((vectorForce g (tiltedMatterLayer a c d) i).1 1) =
      -d i * (localForce (tiltedMatterLayer a c d i)).1 0 -
        (d i * star (d i) + c i * star (c i)) *
          spectralRulerForce g (d*a) i / 361 := by
  rw [tilted_first_matter_force, tilted_second_matter_force]
  unfold chiFrameSide
  ring

/-- The second transverse direction, perpendicular to the tilted χ plane,
receives no matter or χ force on this prepared layer. The calculated
laboratory channel mixing stays within transverse/longitudinal coordinates
of one plane. -/
theorem tilted_other_transverse_force_zero (g : C19Lattice Site)
    (a c d : Site → ℂ) (i : Site) :
    (vectorForce g (tiltedMatterLayer a c d) i).1 2 = 0 ∧
      (vectorForce g (tiltedMatterLayer a c d) i).2 2 = 0 := by
  constructor <;>
    unfold vectorForce <;>
    rw [tilted_stencil] <;>
    simp [localForce, onsiteGradient, density, stateOfLayer,
      tiltedMatterLayer, transportResponse, wedgeAdjoint,
      c3ScaleReal, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]

theorem tilted_other_transverse_next_zero [Fintype Site]
    (g : C19Lattice Site) (h : ℝ)
    (a₀ c₀ d₀ a c d : Site → ℂ) (i : Site) :
    let next := vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (tiltedMatterLayer a₀ c₀ d₀))
      (stateOfLayer (tiltedMatterLayer a c d)))
    (next i).1 2 = 0 ∧ (next i).2 2 = 0 := by
  dsimp
  rw [native_vector_step, vectorLayer_stateOfLayer,
    vectorLayer_stateOfLayer]
  have hf := tilted_other_transverse_force_zero g a c d i
  simp [tiltedMatterLayer, hf.1, hf.2,
    Matrix.vecHead, Matrix.vecTail, Pi.add_apply, Pi.sub_apply]

/-- A changing χ frame contributes a separate exact time-frame term to
the same matter field, even before using its equation of motion. -/
theorem chi_frame_time_change (p q p' q' u v : ℂ) :
    chiFrameSide p' q' u v = chiFrameSide p q u v +
      chiFrameSide (p' - p) (q' - q) u v := by
  unfold chiFrameSide
  ring

/-- The frame coefficients are read directly from the current χ field;
the radius is its nonzero local magnitude in this real tilted-plane sector. -/
def chiFrameP (layer : VectorLayer Site) (radius : Site → ℂ) (i : Site) : ℂ :=
  (layer i).2 0 / radius i

def chiFrameQ (layer : VectorLayer Site) (radius : Site → ℂ) (i : Site) : ℂ :=
  (layer i).2 1 / radius i

theorem chi_frame_from_field_is_unit (layer : VectorLayer Site)
    (radius : Site → ℂ) (i : Site) (hr : radius i ≠ 0)
    (hnorm : (layer i).2 0 ^ 2 + (layer i).2 1 ^ 2 = radius i ^ 2) :
    chiFrameP layer radius i ^ 2 + chiFrameQ layer radius i ^ 2 = 1 := by
  unfold chiFrameP chiFrameQ
  calc
    ((layer i).2 0 / radius i) ^ 2 + ((layer i).2 1 / radius i) ^ 2 =
        ((layer i).2 0 ^ 2 + (layer i).2 1 ^ 2) / radius i ^ 2 := by ring
    _ = 1 := by rw [hnorm]; exact div_self (pow_ne_zero 2 hr)

/-- The native synchronous update, read in the current χ frame. Both
committed matter layers and the complete action-derived force appear. -/
theorem chi_frame_native_step [Fintype Site]
    (g : C19Lattice Site) (h : ℝ)
    (old now : VectorLayer Site) (p q : Site → ℂ) (i : Site) :
    let next := vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer old) (stateOfLayer now))
    chiFrameSide (p i) (q i) ((next i).1 0) ((next i).1 1) =
      2 * chiFrameSide (p i) (q i) ((now i).1 0) ((now i).1 1) -
        chiFrameSide (p i) (q i) ((old i).1 0) ((old i).1 1) +
        (h : ℂ) ^ 2 * chiFrameSide (p i) (q i)
          ((vectorForce g now i).1 0) ((vectorForce g now i).1 1) := by
  dsimp
  rw [native_vector_step, vectorLayer_stateOfLayer, vectorLayer_stateOfLayer]
  simp [chiFrameSide, Complex.real_smul, Pi.add_apply, Pi.sub_apply]
  ring

/-- The χ-following frame at the next layer adds its exact temporal
connection term. This is an identity of the live native update, not an
independently prescribed force or a held background. -/
theorem chi_frame_live_step [Fintype Site]
    (g : C19Lattice Site) (h : ℝ)
    (old now : VectorLayer Site) (radiusNow radiusNext : Site → ℂ) (i : Site) :
    let next := vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer old) (stateOfLayer now))
    chiFrameSide (chiFrameP next radiusNext i) (chiFrameQ next radiusNext i)
        ((next i).1 0) ((next i).1 1) =
      2 * chiFrameSide (chiFrameP now radiusNow i) (chiFrameQ now radiusNow i)
          ((now i).1 0) ((now i).1 1) -
        chiFrameSide (chiFrameP now radiusNow i) (chiFrameQ now radiusNow i)
          ((old i).1 0) ((old i).1 1) +
        (h : ℂ) ^ 2 *
          chiFrameSide (chiFrameP now radiusNow i) (chiFrameQ now radiusNow i)
            ((vectorForce g now i).1 0) ((vectorForce g now i).1 1) +
        chiFrameSide
          (chiFrameP next radiusNext i - chiFrameP now radiusNow i)
          (chiFrameQ next radiusNext i - chiFrameQ now radiusNow i)
          ((next i).1 0) ((next i).1 1) := by
  dsimp
  rw [chi_frame_time_change,
    chi_frame_native_step g h old now (chiFrameP now radiusNow)
      (chiFrameQ now radiusNow) i]

end
end LeanWeakForce
