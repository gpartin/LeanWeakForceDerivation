import LeanWeakForceDerivation.OccupiedChannelBlocks

/-! Independent phase rotation in the exact occupied planar sector.
The result concerns native components. It does not identify them with
physical electron/neutrino flavors or a weak charged current. -/

namespace LeanWeakForce

open LeanDirac C19Core.CoarseGraining

noncomputable section

variable {Site : Type}

private theorem spectralRulerForce_phase (g : C19Lattice Site)
    (s : Site → ℂ) (z : ℂ) (i : Site) :
    spectralRulerForce g (fun j => z * s j) i =
      z * spectralRulerForce g s i := by
  unfold spectralRulerForce
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Complex.real_smul]
  ring

private theorem unit_phase_norm (z : ℂ) (hz : Complex.normSq z = 1)
    (b : Site → ℂ) (i : Site) :
    Complex.normSq (z * b i) = Complex.normSq (b i) := by
  rw [Complex.normSq_mul, hz, one_mul]

private theorem unit_phase_conj_mul (z : ℂ) (hz : Complex.normSq z = 1) :
    star z * z = 1 := by
  change (starRingEnd ℂ) z * z = 1
  rw [← Complex.normSq_eq_conj_mul_self, hz]
  norm_num

/-- A phase rotation of the second matter channel leaves the first
channel's exact native force unchanged. -/
theorem planar_first_force_phase (g : C19Lattice Site)
    (a b c : Site → ℂ) (z : ℂ) (hz : Complex.normSq z = 1)
    (i : Site) :
    planarPsiForce g a (fun j => z * b j) c a i =
      planarPsiForce g a b c a i := by
  simp [planarPsiForce, unit_phase_norm z hz b i]

/-- The second matter force rotates with its own phase. -/
theorem planar_second_force_phase (g : C19Lattice Site)
    (a b c : Site → ℂ) (z : ℂ) (hz : Complex.normSq z = 1)
    (i : Site) :
    planarPsiForce g a (fun j => z * b j) c (fun j => z * b j) i =
      z * planarPsiForce g a b c b i := by
  have hcb : c * (fun j => z * b j) =
      (fun j => z * (c j * b j)) := by
    funext j
    simp only [Pi.mul_apply]
    ring
  simp only [planarPsiForce]
  rw [unit_phase_norm z hz b i, hcb, spectralRulerForce_phase]
  rw [show (fun j => c j * b j) = c * b from rfl]
  ring

/-- The reciprocal regulator force is unchanged by that unit phase,
including its complete C19 area contribution. -/
theorem planar_chi_force_phase (g : C19Lattice Site)
    (a b c : Site → ℂ) (z : ℂ) (hz : Complex.normSq z = 1)
    (i : Site) :
    planarChiForce g a (fun j => z * b j) c i =
      planarChiForce g a b c i := by
  have hcb : c * (fun j => z * b j) =
      (fun j => z * (c j * b j)) := by
    funext j
    simp only [Pi.mul_apply]
    ring
  have hterm : star (z * b i) *
      spectralRulerForce g (c * (fun j => z * b j)) i =
      star (b i) * spectralRulerForce g (c * b) i := by
    rw [hcb, spectralRulerForce_phase, star_mul]
    calc
      star (b i) * star z * (z * spectralRulerForce g (c * b) i) =
          (star z * z) *
            (star (b i) * spectralRulerForce g (c * b) i) := by ring
      _ = _ := by rw [unit_phase_conj_mul z hz]; ring
  simp only [planarChiForce]
  rw [unit_phase_norm z hz b i, hterm]

/-- The three phase laws hold simultaneously for the full action-derived
native force on arbitrary spatial profiles in the planar sector. -/
theorem planar_native_force_phase (g : C19Lattice Site)
    (a b c : Site → ℂ) (z : ℂ) (hz : Complex.normSq z = 1) :
    vectorForce g (planarMatterLayer a (fun i => z * b i) c) =
      planarMatterLayer (planarPsiForce g a b c a)
        (fun i => z * planarPsiForce g a b c b i)
        (planarChiForce g a b c) := by
  rw [planar_force_exact]
  funext i
  apply Prod.ext
  · funext k
    fin_cases k
    · simpa [planarMatterLayer] using planar_first_force_phase g a b c z hz i
    · simpa [planarMatterLayer] using planar_second_force_phase g a b c z hz i
    · simp [planarMatterLayer]
  · funext k
    fin_cases k
    · simp [planarMatterLayer]
    · simp [planarMatterLayer]
    · simpa [planarMatterLayer] using planar_chi_force_phase g a b c z hz i

/-- The complete synchronous native update, expressed in the three exact
action-derived planar force components. Both input time layers are retained. -/
theorem planar_native_step_exact [Fintype Site]
    (g : C19Lattice Site) (h : ℝ)
    (a₀ b₀ c₀ a b c : Site → ℂ) :
    vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (planarMatterLayer a₀ b₀ c₀))
      (stateOfLayer (planarMatterLayer a b c))) =
    planarMatterLayer
      (fun i => 2 * a i - a₀ i + (h : ℂ)^2 * planarPsiForce g a b c a i)
      (fun i => 2 * b i - b₀ i + (h : ℂ)^2 * planarPsiForce g a b c b i)
      (fun i => 2 * c i - c₀ i + (h : ℂ)^2 * planarChiForce g a b c i) := by
  rw [native_vector_step, vectorLayer_stateOfLayer,
    vectorLayer_stateOfLayer, planar_force_exact]
  funext i
  apply Prod.ext <;> funext k <;> fin_cases k <;>
    simp [planarMatterLayer, Complex.real_smul, two_mul,
      Pi.add_apply, Pi.sub_apply]

def IsPlanarState (q : State Site) : Prop :=
  ∃ a b c : Site → ℂ, q = stateOfLayer (planarMatterLayer a b c)

/-- The full native update keeps arbitrary spatial planar profiles planar.
This discharges the sector hypothesis for later all-layer phase results. -/
theorem planar_native_step_closed [Fintype Site]
    (g : C19Lattice Site) (h : ℝ) (old now : State Site)
    (ho : IsPlanarState old) (hn : IsPlanarState now) :
    IsPlanarState (LeanGauge.advance h (c19Bond g) old now) := by
  obtain ⟨a₀, b₀, c₀, rfl⟩ := ho
  obtain ⟨a, b, c, rfl⟩ := hn
  refine ⟨fun i => 2 * a i - a₀ i + (h : ℂ)^2 * planarPsiForce g a b c a i,
    fun i => 2 * b i - b₀ i + (h : ℂ)^2 * planarPsiForce g a b c b i,
    fun i => 2 * c i - c₀ i + (h : ℂ)^2 * planarChiForce g a b c i, ?_⟩
  exact (stateOfLayer_vectorLayer _).symm.trans
    (congrArg stateOfLayer (planar_native_step_exact g h a₀ b₀ c₀ a b c))

/-- Rotate only the second native matter component of a vector layer. -/
def rotatePlanarLayer (z : ℂ) (q : VectorLayer Site) : VectorLayer Site :=
  fun i => (![(q i).1 0, z * (q i).1 1, (q i).1 2], (q i).2)

theorem rotate_planar_layer (a b c : Site → ℂ) (z : ℂ) :
    rotatePlanarLayer z (planarMatterLayer a b c) =
      planarMatterLayer a (fun i => z * b i) c := by
  funext i
  apply Prod.ext <;> funext k <;> fin_cases k <;>
    simp [rotatePlanarLayer, planarMatterLayer]

/-- An independently rotated second matter channel obeys the same live
two-field native update, including the reciprocal χ response. -/
theorem planar_native_step_phase [Fintype Site]
    (g : C19Lattice Site) (h : ℝ)
    (a₀ b₀ c₀ a b c : Site → ℂ) (z : ℂ)
    (hz : Complex.normSq z = 1) :
    vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (planarMatterLayer a₀ (fun i => z * b₀ i) c₀))
      (stateOfLayer (planarMatterLayer a (fun i => z * b i) c))) =
    rotatePlanarLayer z (vectorLayer (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (planarMatterLayer a₀ b₀ c₀))
      (stateOfLayer (planarMatterLayer a b c)))) := by
  rw [planar_native_step_exact, planar_native_step_exact,
    rotate_planar_layer]
  funext i
  apply Prod.ext
  · funext k
    fin_cases k
    · simp [planarMatterLayer]
      exact Or.inl (planar_first_force_phase g a b c z hz i)
    · simp [planarMatterLayer]
      rw [planar_second_force_phase g a b c z hz i]
      ring
    · simp [planarMatterLayer]
  · funext k
    fin_cases k
    · simp [planarMatterLayer]
    · simp [planarMatterLayer]
    · simp [planarMatterLayer]
      exact Or.inl (planar_chi_force_phase g a b c z hz i)

def rotatePlanarState (z : ℂ) (q : State Site) : State Site :=
  ⟨fun i k => if k = 1 then z * q.psi i k else q.psi i k, q.chi⟩

theorem rotate_planar_state_layer (a b c : Site → ℂ) (z : ℂ) :
    rotatePlanarState z (stateOfLayer (planarMatterLayer a b c)) =
      stateOfLayer (planarMatterLayer a (fun i => z * b i) c) := by
  apply C19Core.CoarseGraining.state_ext
  · funext i k
    fin_cases k <;>
      simp [rotatePlanarState, stateOfLayer, planarMatterLayer]
  · rfl

theorem rotate_planar_state_vector (q : State Site) (z : ℂ) :
    vectorLayer (rotatePlanarState z q) =
      rotatePlanarLayer z (vectorLayer q) := by
  funext i
  apply Prod.ext <;> funext k <;> fin_cases k <;>
    simp [rotatePlanarState, rotatePlanarLayer, vectorLayer, atSite]

/-- An independent unit phase of the second matter channel commutes with
the exact native update whenever both committed layers lie in the planar
sector. No frozen regulator or selected spatial profile is used. -/
theorem planar_native_advance_phase [Fintype Site]
    (g : C19Lattice Site) (h : ℝ)
    (a₀ b₀ c₀ a b c : Site → ℂ) (z : ℂ)
    (hz : Complex.normSq z = 1) :
    LeanGauge.advance h (c19Bond g)
      (rotatePlanarState z (stateOfLayer (planarMatterLayer a₀ b₀ c₀)))
      (rotatePlanarState z (stateOfLayer (planarMatterLayer a b c))) =
    rotatePlanarState z (LeanGauge.advance h (c19Bond g)
      (stateOfLayer (planarMatterLayer a₀ b₀ c₀))
      (stateOfLayer (planarMatterLayer a b c))) := by
  rw [rotate_planar_state_layer, rotate_planar_state_layer]
  have hv := planar_native_step_phase g h a₀ b₀ c₀ a b c z hz
  rw [← rotate_planar_state_vector] at hv
  exact (congrArg stateOfLayer hv).trans (by
    simp only [stateOfLayer_vectorLayer])

/-- Consequently the phase-rotated history also satisfies every native
update when the original freely evolving history remains planar. -/
theorem planar_history_phase [Fintype Site]
    (g : C19Lattice Site) (h : ℝ)
    (q : ℕ → State Site) (z : ℂ)
    (hz : Complex.normSq z = 1)
    (planar : ∀ n, ∃ a b c : Site → ℂ,
      q n = stateOfLayer (planarMatterLayer a b c))
    (free : ∀ n, LeanGauge.advance h (c19Bond g)
      (q n) (q (n + 1)) = q (n + 2)) :
    ∀ n, LeanGauge.advance h (c19Bond g)
      (rotatePlanarState z (q n))
      (rotatePlanarState z (q (n + 1))) =
        rotatePlanarState z (q (n + 2)) := by
  intro n
  obtain ⟨a₀, b₀, c₀, hn⟩ := planar n
  obtain ⟨a, b, c, hn1⟩ := planar (n + 1)
  calc
    LeanGauge.advance h (c19Bond g)
        (rotatePlanarState z (q n))
        (rotatePlanarState z (q (n + 1))) =
        rotatePlanarState z (LeanGauge.advance h (c19Bond g)
          (q n) (q (n + 1))) := by
            rw [hn, hn1]
            exact planar_native_advance_phase g h a₀ b₀ c₀ a b c z hz
    _ = rotatePlanarState z (q (n + 2)) :=
      congrArg (rotatePlanarState z) (free n)

/-- Two planar initial layers suffice for the unit-phase relation at every
later layer; no repeated planar assumption is imposed on the history. -/
theorem planar_history_phase_from_initial [Fintype Site]
    (g : C19Lattice Site) (h : ℝ)
    (q : ℕ → State Site) (z : ℂ)
    (hz : Complex.normSq z = 1)
    (hzero : IsPlanarState (q 0))
    (hone : IsPlanarState (q 1))
    (free : ∀ n, LeanGauge.advance h (c19Bond g)
      (q n) (q (n + 1)) = q (n + 2)) :
    ∀ n, LeanGauge.advance h (c19Bond g)
      (rotatePlanarState z (q n))
      (rotatePlanarState z (q (n + 1))) =
        rotatePlanarState z (q (n + 2)) := by
  have pair : ∀ n, IsPlanarState (q n) ∧ IsPlanarState (q (n + 1)) := by
    intro n
    induction n with
    | zero => exact ⟨hzero, hone⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hs := planar_native_step_closed g h (q n) (q (n + 1)) ih.1 ih.2
      simpa [free n, Nat.succ_eq_add_one, Nat.add_assoc] using hs
  apply planar_history_phase g h q z hz
  · intro n
    exact (pair n).1
  · exact free

end
end LeanWeakForce
