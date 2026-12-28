# Top-down review

## Verified

- Source pin is the C19Workspace main C19Core revision `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`.
- The Lean proof includes onsite energy, wedge-area energy, χ spring, and both kinetic fields. It uses the real periodic C19 inversion map, including the reversal of all eighteen directed face and edge bonds. The exact full action and Hamiltonian are invariant under it.
- No native equation, coupling, or parameter was modified. No `sorry` is admitted in the project proofs.
- The imported registered free Dirac transport matrices give a Lean-checked chirality product. Its left and right projectors exchange under the registered spinor parity. The same theorem specializes to the registered action-derived phase-space readout.
- The new free-sector theorem identifies the unique internal position/velocity transformation compatible with corner-degree grading and momentum reversal. The eight-corner Hamiltonian covariance, both flavor-copy chiral exchanges, involution, and rest-motion covariance are Lean-checked.
- The exact finite and first-variation native response laws are Lean-checked for arbitrary Ψ–χ states. The mirror-paired difference vanishes on inversion-symmetric states and changes sign between inverted backgrounds. Matter-only first response has a local density term and a neighbor wedge-area term; χ's spring has no direct first-order Ψ term.
- The occupied-response control is Lean-checked with symbolic Ψ and χ amplitudes. Equal-size transverse probes have a strictly different centered second response when the ambient Ψ amplitude is nonzero. The C19 area and spring bonds are part of the proof and vanish on the uniform preparation. The occupied uniform state still has zero mirror-paired native response.

## Critical interpretation boundary

Action inversion covariance is **not** a derivation of a weak interaction, parity violation, a left-handed current, SU(2), W/Z mediators, neutrinos, or a weak coupling constant. An asymmetric field state could still break inversion. The new zero-momentum witness proves that pure native site inversion cannot equal derived spinor parity on every lossless free readout state: uniform native fields and velocities are fixed, while derived spinor parity is nontrivial on some zero-momentum readouts. The repo name describes the research target, not a passed force gate.

The reconstructed phase-space parity is necessary and unique *relative to the registered lossless free readout*. It is not independently derived as a symmetry action on the full occupied Ψ–χ history, and no free-sector intertwining theorem can be substituted for a live weak-current result.

The response theorem compares native mirror-paired disturbances, not proven interacting left/right Dirac states. A density gradient can make the local bracket asymmetric without creating a chiral force. A varying wedge is necessary for the direct neighbor-dependent bracket but not sufficient for a weak current. No admitted nonzero chiral background or phase ratio has been derived.

The new transverse curvature gap is an amplitude-direction split, not a chirality measurement. It prevents direct reuse of the identical-channel **zero-Ψ** free tangent theorem for the tested occupied state. It does not prove that every occupied chiral readout fails, that the state is stationary, or that left/right weak responses differ.

The source README and plan explicitly preserve this boundary. The project is **not ready for a LeanPool claim of weak-force emergence**. The next mathematical gate is an exact native-to-chiral readout on one occupied, freely evolving state, followed by a nonzero native left/right response difference or a scoped obstruction.

## Weak-force gate RCA

**Issue:** Emergence of the weak interaction remains inconclusive after the native parity control.

**Why it matters:** The weak force requires a chiral interaction between identified matter states. Inversion symmetry of the action alone does not establish that interaction.

**Symptoms:** Lean proves equal full action and Hamiltonian for spatially inverted C19 configurations, derives the free internal parity map, and proves chiral exchange in both cubical copies. It gives an exact symbolic parity-paired response law, with zero difference on symmetric backgrounds and an explicit local-plus-wedge first-order matter response. The occupied uniform control has a nonzero transverse curvature gap `2 * card(Site) * p² * e²` yet zero native mirror response. A zero-momentum readout witness disproves the identification of pure native site inversion with spinor parity for all free states. There is no proved nonzero interacting left/right difference, charged current, mediator or coupling value in this repository.

The exact mixed Ψ-to-χ action derivative is now proved at arbitrary finite occupied states. The registered free Dirac first zero mode produces `2 * card(Site) * p * r` of χ-source response on a uniform occupied state, so the free Ψ-only embedding is not χ-closed there. This does not test a dressed mode or identify physical chirality.

The result also survives a freely evolving occupied control: Ψ density is one at every site/layer, χ changes phase, and the exact registered Dirac zero mode produces a next-layer χ tangent of `-2/19` with the true previous orbit layer fixed. The reciprocal radial force subblock is derived directly from the same action. This proves nonclosure of the unchanged free Ψ-only embedding on this history, not nonexistence of a coupled four-component sector.

The new exact nonuniform occupied wave has Ψ density one everywhere and admits the pinned full spatial first variation in its three-amplitude invariant sector. A Lean counterexample to *sector coverage* shows that the registered second free Dirac mode has a matter component this polarization fixes at zero. This is an algebraic scope limit, not evidence that the full native C³ tangent has no dressed Dirac sector.

The full C³ tangent has now been derived and Lean checked without that restriction. Its local and C19 transport derivatives are explicit and reciprocal; the native centered update is differentiated on both field families, then instantiated on the exact occupied wave. This is a force/update identity for arbitrary perturbations. It does **not** prove that four selected perturbations form an invariant Dirac sector, or that left and right responses differ. The earlier free Ψ-only closure failure remains a valid control on the occupied uniform history, not a blanket obstruction on the traveling occupied wave.

**Expected symptoms:** The same occupied native history should supply a derived chiral readout, a nonzero and reproducible left/right interaction difference, and an action-consistent low-energy charged-current law.

**Root cause:** The pure site pullback does not include the internal cubical/phase-space transformation needed for the derived Dirac parity. The registered free readout uses two identical tangent channels at Ψ = 0, while the occupied onsite quartic separates radial and orthogonal Ψ responses. The mathematical bridge to interacting left/right Dirac states has not been derived. The parity-symmetric action also cannot distinguish a state from its exact inverted partner at the total-energy level; a dynamical state-selection mechanism would need separate proof.

The new live-orbit control identifies another exact source of failed transfer: the occupied Ψ–χ mixed action Hessian drives χ at first order when the registered free mode perturbs Ψ. A Ψ-only tangent readout omits that native coordinate. This is the root cause for this specific readout failure, not a no-go for an action-derived χ-dressed sector.

**Issue:** The spatial tangent proved for the new traveling occupied wave is restricted to one Ψ polarization. **Why it matters:** The registered four-component Dirac readout uses a second matter mode. **Symptoms:** Lean proves the wave's invariant polarization fixes that component to zero while the registered second mode has value one. **Expected symptoms:** A full C³ spatial tangent would admit both modes and track their reciprocal χ response. **Root cause:** The reusable `polarized_native_step_derivative` is an invariant-sector theorem, not the full C³ derivative of the native force. **Corrective action:** Differentiate the complete native Ψ–χ force at the same occupied history, with all three Ψ components and C19 stencil, then test closure of a χ-dressed four-component readout. The weak-force promotion gate remains open.

The first corrective action now passes: `full_native_step_hasDerivAt` and `occupied_wave_full_native_step_hasDerivAt` are exact full-field Lean theorems. **Issue:** No four-component invariant subspace or χ-dressed readout has yet been proved. **Why it matters:** A full Jacobian alone is not a Dirac or weak-force equation. **Symptoms:** The unchanged registered free Ψ-only sector has a nonzero χ tangent on the occupied uniform control, and no replacement readout is certified on the traveling wave. **Expected symptoms:** Four native directions and their χ dressing should map to themselves under the full tangent with a derived parity/chirality action. **Root cause:** The native full-field derivative is known, but its invariant spectral subspace and readout have not been identified. **Corrective action:** Analyze that derivative on the exact occupied wave, solve the invariant-sector equations, and compare its parity partners before making any weak-interaction claim. The weak-force promotion gate remains open.

**Corrective action:** Derive the full occupied tangent and its four-component readout from the unchanged action, retaining the matter-dependent Hessian and live χ response. Prove its inversion/chiral map on one freely evolving occupied history before comparing the resulting left/right responses. If no asymmetry appears, test whether a parity-breaking background is selected by the native dynamics; do not insert a chiral coupling or selector.

## Occupied left/right snapshot RCA

**Issue:** The direct rest-probe left-minus-right position-force comparison does not establish a weak chiral response.

**Why it matters:** A force difference is meaningful only when the two physical probes are represented and followed with the same complete native position/velocity readout.

**Symptoms:** `OccupiedChiralDiagnostic.lean` maps the pure left rest spinor to a native position disturbance with zero velocity, and its right partner to zero position with nonzero velocity. The right instantaneous position-force derivative is therefore zero on the exact occupied wave, and the literal subtraction equals the left position derivative. The full native centered step advances that right velocity by `−h i`, confirming the omitted coordinate matters. Native inversion-odd response on this wave also equals a background-inversion difference.

**Expected symptoms:** An action-derived occupied chiral phase-space readout would provide two admissible matched probe histories and a reproducible left/right interaction difference after both position and velocity are included.

**Root cause:** The imported lossless Dirac map is a free-sector phase-space readout. Treating its position component alone as the full interacting chiral state discards the right probe's velocity and confounds kinematics with coupling. Native site inversion additionally changes the traveling background.

**Corrective action:** Solve the invariant, χ-dressed occupied tangent sector and derive its four-component phase-space readout. Compare matched left/right histories on the same exact background, including their velocity and reciprocal χ response; compare the inverted background as a control. The weak-force gate remains open.

## Discovery limitation

## Occupied channel closure RCA

**Issue:** A common occupied four-component Dirac readout has not yet been derived.

**Why it matters:** Physical left/right probes must be modes of one invariant native Ψ–χ tangent with a common readout; an independently traveling component alone does not establish chirality or a weak current.

**Symptoms:** `OccupiedChannelBlocks.lean` proves the exact two-Ψ/one-χ nonlinear force and synchronous-update sector on the freely running occupied spatial wave. The previously empty Ψ component has zero first-order χ source and zero first-order force in the other Ψ components for arbitrary spatial profiles. The same exact force equations retain reciprocal coupling between the occupied Ψ component and χ. No equal-dispersion invariant graph or four-component chiral map has been proved.

**Expected symptoms:** A derived dressing of the occupied Ψ/χ block would remain invariant under the complete tangent update and, together with the independent second Ψ channel, carry a single four-component Dirac operator and parity/chirality readout.

**Root cause:** The action selects a closed three-field plane, but not a canonical four-component subspace within its coupled occupied Ψ/χ block. The free-vacuum phase-space map does not supply the missing live χ dressing.

**Corrective action:** Use the exact planar force formulas and both committed occupied-wave layers to derive the coupled tangent block, solve its invariant-mode condition without fitting, then test its dispersion and parity map against the closed second Ψ channel. Weak-force promotion remains open.

**Refinement:** `OccupiedRadialCoupling.lean` now proves that the complete occupied-carrier χ tangent is nonzero on the exact freely evolving wave: the native C19 area correction cancels because the two traveling carrier phases have constant product, leaving `−2c`. This rules out a fixed-χ radial extension of the free readout on that wave. It does not rule out a jointly dressed invariant graph. The corrective action above remains the next falsifiable gate.

**Further closure result:** `OccupiedDressedSector.lean` proves that the occupied Ψ/χ sector itself is exact and invariant at every finite native layer. This removes leakage into unused field components as the immediate obstruction. It does not prove that a localized disturbance is stationary or stable, because the derived forces contain spatial C19 terms. The next gate is to solve an actual localized/repeating coupled Ψ–χ profile and derive its four-component readout, rather than equating sector closure with a physical electron.

## Frozen exterior RCA

**Issue:** A static complex χ=19 shell around a Ψ-occupied electron is not a freely evolving exterior under the unchanged native action.

**Why it matters:** An externally held shell could appear to confine a pattern while the unheld Ψ–χ equations do not; it cannot certify a free localized electron or an occupied chiral readout.

**Symptoms:** Lean proves unit Ψ density gives χ force `−19` on a uniform χ=19 exterior. For two repeated layers and `h=1/19`, the next χ is `19−1/19`. The same result holds at a site whose whole C19 neighborhood has these exterior values even if an arbitrary core exists elsewhere.

**Expected symptoms:** A native static boundary would have zero χ force and reproduce χ=19 on the next layer; alternatively a freely moving occupied exterior would preserve its own dynamic orbit while a localized excess remains confined.

**Root cause:** The onsite matter load `ρΨχ` remains nonzero, while the restoring-well and neighbor differences vanish at a uniform χ=19 exterior. A forced χ=19 value supplies the absent counterforce externally.

**Corrective action:** Use the exact freely evolving occupied reference, whose χ has constant magnitude 19 but rotates, and solve the coupled decaying Ψ–χ excess profile against that reference. Check profile recurrence and localization under unrestricted native updates before deriving a four-component chiral readout. The electron and weak-force gates remain open.

## Occupied localized-mode RCA

**Issue:** The Dirac-style first variation has not produced a localized repeating Ψ–χ electron mode on the occupied reference.

**Why it matters:** An invariant field sector and a derived tangent operator do not establish that a spatial packet stays together or supports a physical four-component electron readout.

**Symptoms:** `OccupiedPacketTangent.lean` shows that a Ψ packet with zero value at a site still sources χ there when its C19 area gradient is nonzero. `OccupiedDressedTangent.lean` supplies both exact coupled equations on the live occupied wave, but no nonzero decaying solution of their update has been constructed.

**Expected symptoms:** A nonzero Ψ–χ profile with a decaying tail would satisfy the coupled native tangent recurrence on the same freely evolving reference, remain spatially localized, and admit a common four-component phase-space readout.

**Root cause:** The occupied carrier has a first-order reciprocal χ source absent from the zero-Ψ Dirac tangent. Its C19 area term transmits a sharp matter disturbance into χ beyond the matter support. The prior free-vacuum eigenmodes do not solve this occupied coupled spatial operator.

**Corrective action:** Solve the exact two-field spatial mode problem from `occupied_wave_dressed_matter_force` and `occupied_wave_dressed_chi_force`, including a noncompact decaying tail and both time layers. Verify localization and readout under the unrestricted update before testing any left/right weak interaction. Preserve the native action and the failed sharp-cutoff control.

The C19Workspace `before` inventory currently stops on several unrelated unregistered local checkouts. That is a discovery coverage issue; this review cannot claim there is no prior weak result elsewhere. The exact pinned C19Core action and nearby registered Dirac/Gauge/Higgs projects were inspected directly.
