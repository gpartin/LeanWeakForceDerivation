import LeanWeakForceDerivation.OccupiedSpatialTangent

/-! Full C³ variation primitives for the unchanged native Ψ–χ step.
No polarization, background value, or Dirac readout is assumed here. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site : Type}

/-- The action's ordinary affine test line, retaining every complex component
of Ψ and χ at every site. -/
def fullFieldLine (q d : VectorLayer Site) (eps : ℝ) : VectorLayer Site :=
  vectorLayer (stateLine (stateOfLayer q) (stateOfLayer d) eps)

/-- Exact quadratic response of the transported exterior-area channel on
the full native configuration space. -/
theorem full_wedge_line_exact (q d : VectorLayer Site)
    (i : Site) (eps : ℝ) :
    wedge (fullFieldLine q d eps i).2 (fullFieldLine q d eps i).1 =
      c3QuadraticLine (wedge (q i).2 (q i).1)
        (wedgeFirstVariation (stateOfLayer q) (stateOfLayer d) i)
        (wedgeSecondVariation (stateOfLayer d) i) eps := by
  simpa only [fullFieldLine, vectorLayer, atSite, stateOfLayer] using
    wedge_state_line_exact (stateOfLayer q) (stateOfLayer d) i eps

/-- The matter density variation includes all three complex matter
components, including directions missing from a polarized calculation. -/
theorem full_matter_density_line_exact (q d : VectorLayer Site)
    (i : Site) (eps : ℝ) :
    density (fullFieldLine q d eps i).1 =
      density (q i).1 + 2 * eps * c3RealPair (q i).1 (d i).1 +
      eps ^ 2 * density (d i).1 := by
  simpa [fullFieldLine, vectorLayer, atSite, stateLine, stateOfLayer,
    c3QuadraticLine, c3Line, c3Add, c3ScaleReal, c3Zero,
    c3RealPair, density] using
    (density_quadratic_line_exact (q i).1 (d i).1 c3Zero eps)

/-- The regulator density varies independently in all three χ
components. -/
theorem full_regulator_density_line_exact (q d : VectorLayer Site)
    (i : Site) (eps : ℝ) :
    density (fullFieldLine q d eps i).2 =
      density (q i).2 + 2 * eps * c3RealPair (q i).2 (d i).2 +
      eps ^ 2 * density (d i).2 := by
  simpa [fullFieldLine, vectorLayer, atSite, stateLine, stateOfLayer,
    c3QuadraticLine, c3Line, c3Add, c3ScaleReal, c3Zero,
    c3RealPair, density] using
    (density_quadratic_line_exact (q i).2 (d i).2 c3Zero eps)

theorem full_matter_density_hasDerivAt (q d : VectorLayer Site) (i : Site) :
    HasDerivAt (fun eps : ℝ => density (fullFieldLine q d eps i).1)
      (2 * c3RealPair (q i).1 (d i).1) 0 := by
  simpa [fullFieldLine, vectorLayer, atSite, stateLine, stateOfLayer,
    c3QuadraticLine, c3Line, c3Add, c3ScaleReal, c3Zero] using
    (density_quadratic_line_hasDerivAt (q i).1 (d i).1 c3Zero)

theorem full_regulator_density_hasDerivAt (q d : VectorLayer Site) (i : Site) :
    HasDerivAt (fun eps : ℝ => density (fullFieldLine q d eps i).2)
      (2 * c3RealPair (q i).2 (d i).2) 0 := by
  simpa [fullFieldLine, vectorLayer, atSite, stateLine, stateOfLayer,
    c3QuadraticLine, c3Line, c3Add, c3ScaleReal, c3Zero] using
    (density_quadratic_line_hasDerivAt (q i).2 (d i).2 c3Zero)

/-- The complete linear coefficient of the two spatially transported
channels: the wedge response and the χ spring response. -/
def fullChannelTangent (q d : VectorLayer Site) : VectorLayer Site :=
  fun i => (wedgeFirstVariation (stateOfLayer q) (stateOfLayer d) i, (d i).2)

def fullChannelQuadratic (d : VectorLayer Site) : VectorLayer Site :=
  fun i => (wedgeSecondVariation (stateOfLayer d) i, 0)

theorem full_channels_line_exact (q d : VectorLayer Site)
    (i : Site) (eps : ℝ) :
    channels (fullFieldLine q d eps i) =
      channels (q i) + eps • fullChannelTangent q d i +
        eps ^ 2 • fullChannelQuadratic d i := by
  have hw := full_wedge_line_exact q d i eps
  apply Prod.ext
  · funext c
    have hc := congrFun hw c
    simpa [channels, fullChannelTangent, fullChannelQuadratic,
      c3QuadraticLine, c3Add, c3ScaleReal, Complex.real_smul] using hc
  · funext c
    simp [channels, fullChannelTangent, fullChannelQuadratic,
      fullFieldLine, vectorLayer, atSite, stateLine, stateOfLayer,
      c3Line, c3Add, c3ScaleReal, Complex.real_smul]

/-- The full C19 stencil carries the same linear and quadratic coefficients
as the exact native transported channels. -/
theorem full_vectorStencil_line_exact (g : C19Lattice Site)
    (q d : VectorLayer Site) (i : Site) (eps : ℝ) :
    vectorStencil g (channels ∘ fullFieldLine q d eps) i =
      vectorStencil g (channels ∘ q) i +
        eps • vectorStencil g (fullChannelTangent q d) i +
        eps ^ 2 • vectorStencil g (fullChannelQuadratic d) i := by
  simp only [vectorStencil, Function.comp_apply,
    full_channels_line_exact]
  simp [smul_add, smul_sub, smul_smul, Finset.sum_add_distrib,
    Finset.smul_sum]
  have hmul (x : C19Neighbor) :
      eps * (2 * c19Weight x) = 2 * c19Weight x * eps := mul_comm _ _
  have hmul2 (x : C19Neighbor) :
      eps ^ 2 * (2 * c19Weight x) = 2 * c19Weight x * eps ^ 2 := mul_comm _ _
  simp_rw [hmul, hmul2]
  abel

private theorem quadratic_c3_component_derivative
    (a b c : C3) (k : Fin 3) :
    HasDerivAt (fun eps : ℝ => (a + eps • b + eps ^ 2 • c) k)
      (b k) 0 := by
  have hconst : HasDerivAt (fun _ : ℝ => a k) 0 0 := hasDerivAt_const _ _
  have hlinear : HasDerivAt (fun eps : ℝ => eps • b k) (b k) 0 :=
    by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (b k)
  have hquadratic : HasDerivAt (fun eps : ℝ => eps ^ 2 • c k) 0 0 := by
    convert (hasDerivAt_pow 2 (0 : ℝ)).smul_const (c k) using 1
    norm_num
  convert (hconst.add hlinear).add hquadratic using 1
  simp

/-- The spatial first variation of the complete 19-point transport input.
Both C3 channels are retained, including all matter polarizations. -/
theorem full_vectorStencil_hasDerivAt (g : C19Lattice Site)
    (q d : VectorLayer Site) (i : Site) (k : Fin 3) :
    HasDerivAt
      (fun eps : ℝ => (vectorStencil g (channels ∘ fullFieldLine q d eps) i).1 k)
      ((vectorStencil g (fullChannelTangent q d) i).1 k) 0 ∧
    HasDerivAt
      (fun eps : ℝ => (vectorStencil g (channels ∘ fullFieldLine q d eps) i).2 k)
      ((vectorStencil g (fullChannelTangent q d) i).2 k) 0 := by
  constructor
  · have h := quadratic_c3_component_derivative
      (vectorStencil g (channels ∘ q) i).1
      (vectorStencil g (fullChannelTangent q d) i).1
      (vectorStencil g (fullChannelQuadratic d) i).1 k
    convert h using 1
    funext eps
    rw [full_vectorStencil_line_exact]
    rfl
  · have h := quadratic_c3_component_derivative
      (vectorStencil g (channels ∘ q) i).2
      (vectorStencil g (fullChannelTangent q d) i).2
      (vectorStencil g (fullChannelQuadratic d) i).2 k
    convert h using 1
    funext eps
    rw [full_vectorStencil_line_exact]
    rfl

private theorem full_matter_component_hasDerivAt
    (q d : VectorLayer Site) (i : Site) (k : Fin 3) :
    HasDerivAt (fun eps : ℝ => (fullFieldLine q d eps i).1 k)
      ((d i).1 k) 0 := by
  simpa [fullFieldLine, vectorLayer, atSite, stateLine, stateOfLayer,
    c3Line, c3Add, c3ScaleReal] using
    ((hasDerivAt_id (0 : ℝ)).smul_const ((d i).1 k)).const_add ((q i).1 k)

private theorem full_regulator_component_hasDerivAt
    (q d : VectorLayer Site) (i : Site) (k : Fin 3) :
    HasDerivAt (fun eps : ℝ => (fullFieldLine q d eps i).2 k)
      ((d i).2 k) 0 := by
  simpa [fullFieldLine, vectorLayer, atSite, stateLine, stateOfLayer,
    c3Line, c3Add, c3ScaleReal] using
    ((hasDerivAt_id (0 : ℝ)).smul_const ((d i).2 k)).const_add ((q i).2 k)

/-- The full C³ onsite matter-force derivative. The density feedback from
all matter and regulator components is retained. -/
theorem full_local_matter_force_hasDerivAt
    (q d : VectorLayer Site) (i : Site) (k : Fin 3) :
    HasDerivAt (fun eps : ℝ => (localForce (fullFieldLine q d eps i)).1 k)
      (-((2 * c3RealPair (q i).2 (d i).2 +
           2 * c3RealPair (q i).1 (d i).1 : ℝ) : ℂ) * (q i).1 k -
       (((density (q i).2 + density (q i).1 : ℝ) : ℂ) * (d i).1 k)) 0 := by
  have hχ := full_regulator_density_hasDerivAt q d i
  have hψ := full_matter_density_hasDerivAt q d i
  have hfield := full_matter_component_hasDerivAt q d i k
  have h := ((hχ.add hψ).ofReal_comp.mul hfield).neg
  convert h using 1
  · funext eps
    simp [localForce, onsiteGradient, fullFieldLine, vectorLayer, atSite,
      stateLine, stateOfLayer, c3Line, c3Add, c3ScaleReal]
  · simp [fullFieldLine, vectorLayer, atSite, stateLine, stateOfLayer,
      c3Line]
    ring

private theorem full_well_hasDerivAt
    (q d : VectorLayer Site) (i : Site) :
    HasDerivAt
      (fun eps : ℝ => calibrationWell (density (fullFieldLine q d eps i).2))
      (wellSlope (density (q i).2) *
        (2 * c3RealPair (q i).2 (d i).2)) 0 := by
  have hχ := full_regulator_density_hasDerivAt q d i
  have h := (((hχ.sub_const (19 ^ 2)).pow 5).const_mul 3).div_const (19 ^ 8)
  convert h using 1
  · rfl
  · simp [fullFieldLine, vectorLayer, atSite, stateLine, stateOfLayer,
      c3Line, wellSlope]
    ring

/-- The full C³ onsite χ-force derivative, including the derivative of
the native restoring well and the reciprocal Ψ density source. -/
theorem full_local_regulator_force_hasDerivAt
    (q d : VectorLayer Site) (i : Site) (k : Fin 3) :
    HasDerivAt (fun eps : ℝ => (localForce (fullFieldLine q d eps i)).2 k)
      (-((2 * c3RealPair (q i).1 (d i).1 +
           wellSlope (density (q i).2) *
             (2 * c3RealPair (q i).2 (d i).2) : ℝ) : ℂ) * (q i).2 k -
       (((density (q i).1 + calibrationWell (density (q i).2) : ℝ) : ℂ) *
         (d i).2 k)) 0 := by
  have hψ := full_matter_density_hasDerivAt q d i
  have hw := full_well_hasDerivAt q d i
  have hfield := full_regulator_component_hasDerivAt q d i k
  have h := ((hψ.add hw).ofReal_comp.mul hfield).neg
  convert h using 1
  · funext eps
    simp [localForce, onsiteGradient, calibrationWell,
      fullFieldLine, vectorLayer, atSite, stateLine, stateOfLayer,
      c3Line, c3Add, c3ScaleReal]
  · simp [fullFieldLine, vectorLayer, atSite, stateLine, stateOfLayer,
      c3Line]
    ring

/-- Exact cubic expansion of the oriented wedge adjoint when its first
native argument changes affinely and its transported input changes
quadratically. This keeps the conjugation required by the real action. -/
theorem wedgeAdjoint_full_line_exact
    (p dp s ds sq : C3) (eps : ℝ) :
    wedgeAdjoint (c3Line p dp eps) (c3QuadraticLine s ds sq eps) =
      wedgeAdjoint p s +
        eps • (wedgeAdjoint dp s + wedgeAdjoint p ds) +
        eps ^ 2 • (wedgeAdjoint dp ds + wedgeAdjoint p sq) +
        eps ^ 3 • wedgeAdjoint dp sq := by
  funext k
  fin_cases k <;>
    simp [wedgeAdjoint, c3Line, c3QuadraticLine, c3Add,
      c3ScaleReal, Complex.real_smul, Pi.add_apply, Pi.smul_apply] <;>
    ring

private theorem cubic_c3_component_derivative
    (a b c d : C3) (k : Fin 3) :
    HasDerivAt (fun eps : ℝ =>
      (a + eps • b + eps ^ 2 • c + eps ^ 3 • d) k)
      (b k) 0 := by
  have hbase := quadratic_c3_component_derivative a b c k
  have hcubic : HasDerivAt (fun eps : ℝ => eps ^ 3 • d k) 0 0 := by
    convert (hasDerivAt_pow 3 (0 : ℝ)).smul_const (d k) using 1
    norm_num
  convert hbase.add hcubic using 1
  simp

theorem wedgeAdjoint_full_line_hasDerivAt
    (p dp s ds sq : C3) (k : Fin 3) :
    HasDerivAt (fun eps : ℝ =>
      wedgeAdjoint (c3Line p dp eps) (c3QuadraticLine s ds sq eps) k)
      ((wedgeAdjoint dp s + wedgeAdjoint p ds) k) 0 := by
  have h := cubic_c3_component_derivative
    (wedgeAdjoint p s)
    (wedgeAdjoint dp s + wedgeAdjoint p ds)
    (wedgeAdjoint dp ds + wedgeAdjoint p sq)
    (wedgeAdjoint dp sq) k
  convert h using 1
  funext eps
  rw [wedgeAdjoint_full_line_exact]

def fullTransportTangent (p dp s ds : SiteVector) : SiteVector :=
  (c3ScaleReal (1 / (19 : ℝ) ^ 2)
      (wedgeAdjoint dp.2 s.1 + wedgeAdjoint p.2 ds.1),
   -c3ScaleReal (1 / (19 : ℝ) ^ 2)
      (wedgeAdjoint dp.1 s.1 + wedgeAdjoint p.1 ds.1) + ds.2)

/-- Full reciprocal transport response, including the variation of the
field multiplying the C19 stencil and the variation of the stencil itself. -/
theorem transportResponse_full_hasDerivAt
    (p dp s ds sq : SiteVector) (k : Fin 3) :
    let pLine := fun eps : ℝ =>
      (c3Line p.1 dp.1 eps, c3Line p.2 dp.2 eps)
    let sLine := fun eps : ℝ =>
      (c3QuadraticLine s.1 ds.1 sq.1 eps,
       c3QuadraticLine s.2 ds.2 sq.2 eps)
    HasDerivAt (fun eps => (transportResponse (pLine eps) (sLine eps)).1 k)
      ((fullTransportTangent p dp s ds).1 k) 0 ∧
    HasDerivAt (fun eps => (transportResponse (pLine eps) (sLine eps)).2 k)
      ((fullTransportTangent p dp s ds).2 k) 0 := by
  dsimp only
  constructor
  · have h := (wedgeAdjoint_full_line_hasDerivAt
      p.2 dp.2 s.1 ds.1 sq.1 k).div_const (19 ^ 2)
    convert h using 1
    · funext eps
      simp [transportResponse, c3ScaleReal]
      ring
    · simp [fullTransportTangent, c3ScaleReal]
      ring
  · have harea := (wedgeAdjoint_full_line_hasDerivAt
      p.1 dp.1 s.1 ds.1 sq.1 k).neg.div_const (19 ^ 2)
    have hspring : HasDerivAt
        (fun eps : ℝ => (c3QuadraticLine s.2 ds.2 sq.2 eps) k)
        (ds.2 k) 0 := by
      simpa [c3QuadraticLine, c3Add, c3ScaleReal,
        Complex.real_smul] using
        quadratic_c3_component_derivative s.2 ds.2 sq.2 k
    have h := harea.add hspring
    convert h using 1
    · funext eps
      simp [transportResponse, c3ScaleReal]
      ring
    · simp [fullTransportTangent, c3ScaleReal]
      ring

/-- Exact first-variation coefficient of the full onsite Ψ–χ force. -/
def fullLocalTangent (p dp : SiteVector) : SiteVector :=
  (fun k =>
    -((2 * c3RealPair p.2 dp.2 + 2 * c3RealPair p.1 dp.1 : ℝ) : ℂ) * p.1 k -
      (((density p.2 + density p.1 : ℝ) : ℂ) * dp.1 k),
   fun k =>
    -((2 * c3RealPair p.1 dp.1 +
        wellSlope (density p.2) * (2 * c3RealPair p.2 dp.2) : ℝ) : ℂ) * p.2 k -
      (((density p.1 + calibrationWell (density p.2) : ℝ) : ℂ) * dp.2 k))

/-- Full spatial tangent of the native force, before the centered update.
It includes all three components of both fields, all 19 neighbors, and the
variation of the field multiplying the transported wedge channel. -/
def fullForceTangent (g : C19Lattice Site) (q d : VectorLayer Site)
    (i : Site) : SiteVector :=
  fullLocalTangent (q i) (d i) +
    fullTransportTangent (q i) (d i)
      (vectorStencil g (channels ∘ q) i)
      (vectorStencil g (fullChannelTangent q d) i)

theorem full_transport_force_hasDerivAt (g : C19Lattice Site)
    (q d : VectorLayer Site) (i : Site) (k : Fin 3) :
    HasDerivAt (fun eps : ℝ =>
      (transportResponse (fullFieldLine q d eps i)
        (vectorStencil g (channels ∘ fullFieldLine q d eps) i)).1 k)
      ((fullTransportTangent (q i) (d i)
        (vectorStencil g (channels ∘ q) i)
        (vectorStencil g (fullChannelTangent q d) i)).1 k) 0 ∧
    HasDerivAt (fun eps : ℝ =>
      (transportResponse (fullFieldLine q d eps i)
        (vectorStencil g (channels ∘ fullFieldLine q d eps) i)).2 k)
      ((fullTransportTangent (q i) (d i)
        (vectorStencil g (channels ∘ q) i)
        (vectorStencil g (fullChannelTangent q d) i)).2 k) 0 := by
  let s := vectorStencil g (channels ∘ q) i
  let ds := vectorStencil g (fullChannelTangent q d) i
  let sq := vectorStencil g (fullChannelQuadratic d) i
  have h := transportResponse_full_hasDerivAt (q i) (d i) s ds sq k
  constructor
  · convert h.1 using 1
    funext eps
    rw [full_vectorStencil_line_exact]
    rfl
  · convert h.2 using 1
    funext eps
    rw [full_vectorStencil_line_exact]
    rfl

/-- The complete spatial first variation of the unchanged native force.
No field component is projected away. -/
theorem full_vectorForce_hasDerivAt (g : C19Lattice Site)
    (q d : VectorLayer Site) (i : Site) (k : Fin 3) :
    HasDerivAt (fun eps : ℝ => (vectorForce g (fullFieldLine q d eps) i).1 k)
      ((fullForceTangent g q d i).1 k) 0 ∧
    HasDerivAt (fun eps : ℝ => (vectorForce g (fullFieldLine q d eps) i).2 k)
      ((fullForceTangent g q d i).2 k) 0 := by
  have ht := full_transport_force_hasDerivAt g q d i k
  constructor
  · have h := (full_local_matter_force_hasDerivAt q d i k).add ht.1
    convert h using 1
    · funext eps
      simp [vectorForce, Pi.add_apply]
    · simp [fullForceTangent, fullLocalTangent, Pi.add_apply]
  · have h := (full_local_regulator_force_hasDerivAt q d i k).add ht.2
    convert h using 1
    · funext eps
      simp [vectorForce, Pi.add_apply]
    · simp [fullForceTangent, fullLocalTangent, Pi.add_apply]

/-- The exact full C³ tangent update induced by the pinned synchronous
two-field native step. -/
def fullStepTangent (g : C19Lattice Site) (h : ℝ)
    (now dold dnow : VectorLayer Site) (i : Site) : SiteVector :=
  (fun k => scalarCenteredStep h ((dold i).1 k) ((dnow i).1 k)
      ((fullForceTangent g now dnow i).1 k),
   fun k => scalarCenteredStep h ((dold i).2 k) ((dnow i).2 k)
      ((fullForceTangent g now dnow i).2 k))

theorem full_native_step_hasDerivAt [Fintype Site]
    (g : C19Lattice Site) (h : ℝ)
    (old now dold dnow : VectorLayer Site) (i : Site) (k : Fin 3) :
    let next := fun eps : ℝ => vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (fullFieldLine old dold eps))
      (stateOfLayer (fullFieldLine now dnow eps)))
    HasDerivAt (fun eps => (next eps i).1 k)
      ((fullStepTangent g h now dold dnow i).1 k) 0 ∧
    HasDerivAt (fun eps => (next eps i).2 k)
      ((fullStepTangent g h now dold dnow i).2 k) 0 := by
  dsimp only
  have hf := full_vectorForce_hasDerivAt g now dnow i k
  constructor
  · have h := centered_step_derivative h
      (full_matter_component_hasDerivAt old dold i k)
      (full_matter_component_hasDerivAt now dnow i k) hf.1
    convert h using 1
    · funext eps
      rw [native_vector_step]
      simp [scalarCenteredStep, fullFieldLine,
        Pi.add_apply, Complex.real_smul, two_mul]
    · rfl
  · have h := centered_step_derivative h
      (full_regulator_component_hasDerivAt old dold i k)
      (full_regulator_component_hasDerivAt now dnow i k) hf.2
    convert h using 1
    · funext eps
      rw [native_vector_step]
      simp [scalarCenteredStep, fullFieldLine,
        Pi.add_apply, Complex.real_smul, two_mul]
    · rfl

/-- The complete, unprojected tangent is available on each pair of layers
of the exact freely evolving occupied wave. No free-spinor restriction is
assumed in the perturbation. -/
theorem occupied_wave_full_native_step_hasDerivAt
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (dold dnow : VectorLayer (PeriodicCubicSite L))
    (i : PeriodicCubicSite L) (k : Fin 3) :
    let old := vectorLayer (periodicTwoChi L 1 0 361 h n)
    let now := vectorLayer (periodicTwoChi L 1 0 361 h (n + 1))
    let next := fun eps : ℝ => vectorLayer (LeanGauge.advance h
      (c19Bond (periodicC19Geometry L))
      (stateOfLayer (fullFieldLine old dold eps))
      (stateOfLayer (fullFieldLine now dnow eps)))
    HasDerivAt (fun eps => (next eps i).1 k)
      ((fullStepTangent (periodicC19Geometry L) h now dold dnow i).1 k) 0 ∧
    HasDerivAt (fun eps => (next eps i).2 k)
      ((fullStepTangent (periodicC19Geometry L) h now dold dnow i).2 k) 0 := by
  exact full_native_step_hasDerivAt (periodicC19Geometry L) h
    (vectorLayer (periodicTwoChi L 1 0 361 h n))
    (vectorLayer (periodicTwoChi L 1 0 361 h (n + 1))) dold dnow i k

end
end LeanWeakForce
