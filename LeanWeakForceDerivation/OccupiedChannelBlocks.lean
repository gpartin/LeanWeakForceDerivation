import LeanWeakForceDerivation.FullSpatialTangent

/-! A direct component-level test of the complete occupied tangent.
The base has matter in component zero and regulator in component two,
as does the exact freely evolving occupied spatial wave. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site : Type}

def occupiedAxisLayer (a c : Site → ℂ) : VectorLayer Site :=
  fun i => (![a i, 0, 0], ![0, 0, c i])

def transverseMatterDirection (b : Site → ℂ) : VectorLayer Site :=
  fun i => (![0, b i, 0], ![0, 0, 0])

/-- At the occupied axis background, the onsite tangent of a second
matter polarization has no regulator component or carrier component. -/
theorem transverse_onsite_shape (a b c : Site → ℂ) (i : Site) :
    (fullLocalTangent (occupiedAxisLayer a c i)
      (transverseMatterDirection b i)).1 0 = 0 ∧
    (fullLocalTangent (occupiedAxisLayer a c i)
      (transverseMatterDirection b i)).1 2 = 0 ∧
    (fullLocalTangent (occupiedAxisLayer a c i)
      (transverseMatterDirection b i)).2 = (fun _ => 0) := by
  constructor
  · simp [fullLocalTangent, occupiedAxisLayer,
      transverseMatterDirection, c3RealPair, Fin.sum_univ_three]
  constructor
  · simp [fullLocalTangent, occupiedAxisLayer,
      transverseMatterDirection, c3RealPair, Fin.sum_univ_three]
  · funext k
    fin_cases k <;>
      simp [fullLocalTangent, occupiedAxisLayer,
        transverseMatterDirection, c3RealPair, Fin.sum_univ_three]

/-- The linearized area channel of the second matter polarization has
only wedge component two. Its regulator-spring direction is zero. -/
theorem transverse_channel_shape (a b c : Site → ℂ) (i : Site) :
    (fullChannelTangent (occupiedAxisLayer a c)
      (transverseMatterDirection b) i).1 0 = 0 ∧
    (fullChannelTangent (occupiedAxisLayer a c)
      (transverseMatterDirection b) i).1 1 = 0 ∧
    (fullChannelTangent (occupiedAxisLayer a c)
      (transverseMatterDirection b) i).2 = (fun _ => 0) := by
  constructor
  · simp [fullChannelTangent, occupiedAxisLayer,
      transverseMatterDirection, wedgeFirstVariation,
      stateOfLayer, wedge, c3Add]
  constructor
  · simp [fullChannelTangent, occupiedAxisLayer,
      transverseMatterDirection, wedgeFirstVariation,
      stateOfLayer, wedge, c3Add]
  · funext k
    fin_cases k <;>
      simp [fullChannelTangent, occupiedAxisLayer,
        transverseMatterDirection, wedgeFirstVariation,
        stateOfLayer, wedge, c3Add]

theorem stencil_first_zero (g : C19Lattice Site)
    (u : VectorLayer Site) (i : Site) (k : Fin 3)
    (hu : ∀ j, (u j).1 k = 0) :
    (vectorStencil g u i).1 k = 0 := by
  let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj k).comp
    (ContinuousLinearMap.fst ℝ C3 C3)
  change eval (vectorStencil g u i) = 0
  simp [vectorStencil, map_sum, eval, hu, Complex.real_smul]

theorem stencil_second_zero (g : C19Lattice Site)
    (u : VectorLayer Site) (i : Site) (k : Fin 3)
    (hu : ∀ j, (u j).2 k = 0) :
    (vectorStencil g u i).2 k = 0 := by
  let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj k).comp
    (ContinuousLinearMap.snd ℝ C3 C3)
  change eval (vectorStencil g u i) = 0
  simp [vectorStencil, map_sum, eval, hu, Complex.real_smul]

theorem occupied_axis_stencil_shape (g : C19Lattice Site)
    (a c : Site → ℂ) (i : Site) :
    (vectorStencil g (channels ∘ occupiedAxisLayer a c) i).1 0 = 0 ∧
    (vectorStencil g (channels ∘ occupiedAxisLayer a c) i).1 2 = 0 := by
  constructor
  · apply stencil_first_zero
    intro j
    simp [channels, occupiedAxisLayer, wedge]
  · apply stencil_first_zero
    intro j
    simp [channels, occupiedAxisLayer, wedge]

theorem transverse_stencil_shape (g : C19Lattice Site)
    (a b c : Site → ℂ) (i : Site) :
    (vectorStencil g (fullChannelTangent (occupiedAxisLayer a c)
      (transverseMatterDirection b)) i).1 0 = 0 ∧
    (vectorStencil g (fullChannelTangent (occupiedAxisLayer a c)
      (transverseMatterDirection b)) i).1 1 = 0 ∧
    (vectorStencil g (fullChannelTangent (occupiedAxisLayer a c)
      (transverseMatterDirection b)) i).2 = (fun _ => 0) := by
  constructor
  · apply stencil_first_zero
    intro j
    exact (transverse_channel_shape a b c j).1
  constructor
  · apply stencil_first_zero
    intro j
    exact (transverse_channel_shape a b c j).2.1
  · funext k
    apply stencil_second_zero
    intro j
    rw [(transverse_channel_shape a b c j).2.2]

/-- On this occupied axis background, the absent Ψ polarization does
not source any χ acceleration at first order, even with the full
spatial stencil and reciprocal area response. -/
theorem transverse_force_chi_zero (g : C19Lattice Site)
    (a b c : Site → ℂ) (i : Site) :
    (fullForceTangent g (occupiedAxisLayer a c)
      (transverseMatterDirection b) i).2 = (fun _ => 0) := by
  have hl := (transverse_onsite_shape a b c i).2.2
  have hs := occupied_axis_stencil_shape g a c i
  have hd := transverse_stencil_shape g a b c i
  funext k
  have hli := congrFun hl k
  simp only [fullForceTangent, Prod.snd_add, Pi.add_apply]
  rw [hli]
  fin_cases k <;>
    simp [fullTransportTangent,
      occupiedAxisLayer, transverseMatterDirection,
      hs.1, hs.2, hd.1, hd.2.1, hd.2.2,
      wedgeAdjoint, c3ScaleReal, Matrix.vecHead, Matrix.vecTail]

theorem transverse_force_other_matter_zero (g : C19Lattice Site)
    (a b c : Site → ℂ) (i : Site) :
    (fullForceTangent g (occupiedAxisLayer a c)
      (transverseMatterDirection b) i).1 0 = 0 ∧
    (fullForceTangent g (occupiedAxisLayer a c)
      (transverseMatterDirection b) i).1 2 = 0 := by
  have hl := transverse_onsite_shape a b c i
  have hs := occupied_axis_stencil_shape g a c i
  have hd := transverse_stencil_shape g a b c i
  constructor
  · simp only [fullForceTangent, Prod.fst_add, Pi.add_apply]
    rw [hl.1]
    simp [fullTransportTangent, occupiedAxisLayer,
      transverseMatterDirection, hs.1, hs.2, hd.1,
      hd.2.1, hd.2.2, wedgeAdjoint, c3ScaleReal]
  · simp only [fullForceTangent, Prod.fst_add, Pi.add_apply]
    rw [hl.2.1]
    simp [fullTransportTangent, occupiedAxisLayer,
      transverseMatterDirection, hs.1, hs.2, hd.1,
      hd.2.1, hd.2.2, wedgeAdjoint, c3ScaleReal]

/-- The second matter polarization is a closed complex tangent channel;
its output remains in the same channel after the complete native force. -/
theorem transverse_force_invariant (g : C19Lattice Site)
    (a b c : Site → ℂ) :
    fullForceTangent g (occupiedAxisLayer a c)
      (transverseMatterDirection b) =
    transverseMatterDirection (fun i =>
      (fullForceTangent g (occupiedAxisLayer a c)
        (transverseMatterDirection b) i).1 1) := by
  funext i
  have hχ := transverse_force_chi_zero g a b c i
  have hΨ := transverse_force_other_matter_zero g a b c i
  apply Prod.ext <;> funext k <;> fin_cases k <;>
    simp [transverseMatterDirection, hχ, hΨ.1, hΨ.2]

/-- The full nonlinear sector with two matter polarizations and one live
regulator polarization. The exact occupied traveling wave lies inside it. -/
def planarMatterLayer (a b c : Site → ℂ) : VectorLayer Site :=
  fun i => (![a i, b i, 0], ![0, 0, c i])

theorem planar_stencil (g : C19Lattice Site)
    (a b c : Site → ℂ) (i : Site) :
    vectorStencil g (channels ∘ planarMatterLayer a b c) i =
      (![0, -spectralRulerForce g (c*a) i,
          -spectralRulerForce g (c*b) i],
       ![0, 0, spectralRulerForce g c i]) := by
  apply Prod.ext
  · funext j
    let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.fst ℝ C3 C3)
    change eval (vectorStencil g (channels ∘ planarMatterLayer a b c) i) = _
    fin_cases j <;>
      simp [vectorStencil, map_sum, eval, planarMatterLayer,
        channels, wedge, spectralRulerForce, Complex.real_smul,
        ← Finset.sum_neg_distrib, Pi.mul_apply]
    all_goals
      apply Finset.sum_congr rfl
      intro n _
      ring
  · funext j
    let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.snd ℝ C3 C3)
    change eval (vectorStencil g (channels ∘ planarMatterLayer a b c) i) = _
    fin_cases j <;>
      simp [vectorStencil, map_sum, eval, planarMatterLayer,
        channels, spectralRulerForce, Complex.real_smul]

/-- No native force leaves the two-matter/one-regulator plane, even
with arbitrary spatial dependence and the full reciprocal coupling. -/
theorem planar_force_shape (g : C19Lattice Site)
    (a b c : Site → ℂ) (i : Site) :
    (vectorForce g (planarMatterLayer a b c) i).1 2 = 0 ∧
    (vectorForce g (planarMatterLayer a b c) i).2 0 = 0 ∧
    (vectorForce g (planarMatterLayer a b c) i).2 1 = 0 := by
  unfold vectorForce
  rw [planar_stencil]
  constructor
  · simp [localForce, onsiteGradient, planarMatterLayer,
      stateOfLayer, transportResponse, wedgeAdjoint,
      c3ScaleReal, density, Fin.sum_univ_three,
      Matrix.vecHead, Matrix.vecTail]
  constructor
  · simp [localForce, onsiteGradient, planarMatterLayer,
      stateOfLayer, transportResponse, wedgeAdjoint,
      c3ScaleReal, density, Fin.sum_univ_three,
      Matrix.vecHead, Matrix.vecTail]
  · simp [localForce, onsiteGradient, planarMatterLayer,
      stateOfLayer, transportResponse, wedgeAdjoint,
      c3ScaleReal, density, Fin.sum_univ_three,
      Matrix.vecHead, Matrix.vecTail]

/-- The synchronous two-field update retains that exact nonlinear
plane when both committed input layers lie in it. -/
theorem planar_native_step_shape [Fintype Site]
    (g : C19Lattice Site) (h : ℝ)
    (a₀ b₀ c₀ a b c : Site → ℂ) (i : Site) :
    let next := vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (planarMatterLayer a₀ b₀ c₀))
      (stateOfLayer (planarMatterLayer a b c)))
    (next i).1 2 = 0 ∧ (next i).2 0 = 0 ∧ (next i).2 1 = 0 := by
  dsimp only
  rw [native_vector_step, vectorLayer_stateOfLayer,
    vectorLayer_stateOfLayer]
  obtain ⟨hp, hq, hr⟩ := planar_force_shape g a b c i
  constructor
  · simp [planarMatterLayer, hp, Pi.add_apply, Pi.sub_apply,
      Complex.real_smul, two_nsmul, Matrix.vecHead, Matrix.vecTail]
  constructor
  · simp [planarMatterLayer, hq, Pi.add_apply, Pi.sub_apply,
      Complex.real_smul, two_nsmul, Matrix.vecHead, Matrix.vecTail]
  · simp [planarMatterLayer, hr, Pi.add_apply, Pi.sub_apply,
      Complex.real_smul, two_nsmul, Matrix.vecHead, Matrix.vecTail]

/-- The exact occupied traveling reference used for the weak-force test
belongs to this live, two-matter-channel plane at every time layer. -/
theorem occupied_wave_in_planar_sector
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ) :
    vectorLayer (periodicTwoChi L 1 0 361 h n) =
      planarMatterLayer (occupiedTwoChiAmplitudes L h n 0)
        (fun _ => 0) (occupiedTwoChiAmplitudes L h n 2) := by
  rw [occupied_two_chi_wave_is_polarized, vectorLayer_stateOfLayer]
  funext i
  apply Prod.ext <;> funext k <;> fin_cases k <;>
    simp [polarizedLayer, planarMatterLayer,
      occupiedTwoChiAmplitudes]

theorem occupied_wave_axis_layer
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ) :
    vectorLayer (periodicTwoChi L 1 0 361 h n) =
      occupiedAxisLayer (occupiedTwoChiAmplitudes L h n 0)
        (occupiedTwoChiAmplitudes L h n 2) := by
  rw [occupied_wave_in_planar_sector]
  funext i
  apply Prod.ext <;> funext k <;> fin_cases k <;>
    simp [planarMatterLayer, occupiedAxisLayer]

/-- The verified χ-free second matter tangent is present on every
layer of the same exact, spatially varying occupied wave. -/
theorem occupied_wave_transverse_force_invariant
    (L : ℕ) [NeZero L] (h : ℝ) (n : ℕ)
    (b : PeriodicCubicSite L → ℂ) :
    fullForceTangent (periodicC19Geometry L)
      (vectorLayer (periodicTwoChi L 1 0 361 h n))
      (transverseMatterDirection b) =
    transverseMatterDirection (fun i =>
      (fullForceTangent (periodicC19Geometry L)
        (vectorLayer (periodicTwoChi L 1 0 361 h n))
        (transverseMatterDirection b) i).1 1) := by
  rw [occupied_wave_axis_layer]
  exact transverse_force_invariant (periodicC19Geometry L)
    (occupiedTwoChiAmplitudes L h n 0) b
    (occupiedTwoChiAmplitudes L h n 2)

/-- Exact native matter force for either component of the planar sector.
The same formula applies to both matter polarizations. -/
def planarPsiForce (g : C19Lattice Site)
    (a b c u : Site → ℂ) (i : Site) : ℂ :=
  -((Complex.normSq (a i) + Complex.normSq (b i) +
      Complex.normSq (c i) : ℝ) : ℂ) * u i +
    star (c i) * spectralRulerForce g (c*u) i / 361

/-- Exact reciprocal χ force; both matter polarizations contribute. -/
def planarChiForce (g : C19Lattice Site)
    (a b c : Site → ℂ) (i : Site) : ℂ :=
  -((Complex.normSq (a i) + Complex.normSq (b i) +
      calibrationWell (Complex.normSq (c i)) : ℝ) : ℂ) * c i +
    spectralRulerForce g c i +
    (star (a i) * spectralRulerForce g (c*a) i +
      star (b i) * spectralRulerForce g (c*b) i) / 361

/-- The three scalar equations are derived from the complete native
Ψ–χ action force, with no imposed motion or fixed regulator. -/
theorem planar_force_exact (g : C19Lattice Site)
    (a b c : Site → ℂ) :
    vectorForce g (planarMatterLayer a b c) =
      planarMatterLayer (planarPsiForce g a b c a)
        (planarPsiForce g a b c b)
        (planarChiForce g a b c) := by
  funext i
  unfold vectorForce
  rw [planar_stencil]
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [localForce, onsiteGradient, density, Fin.sum_univ_three,
      stateOfLayer, transportResponse, planarMatterLayer,
      wedgeAdjoint, c3ScaleReal, planarPsiForce, planarChiForce,
      calibrationWell, Matrix.vecHead, Matrix.vecTail,
      add_comm] <;> ring

end
end LeanWeakForce
