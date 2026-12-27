# Weak-interaction derivation plan

## Authority and discovery

- Start at C19Core `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`, the current C19Workspace main pin at `0fc5277064d36e3cd1cf8a86307265a5ca8738f9`. The action, geometry and field files are unchanged from the initially tested `57b1b5123c87c1682579c48e507bd1827476f6d5`; the newer core adds a stencil extension and consumer workflow.
- The action has two complex three-component fields, a sixth-power radial well, onsite density coupling, wedge-area coupling, and a directed C19 chi spring. The current normalized kinetic weight is 1. This plan does not change the action.
- Related registered source pins: LeanDiracDerivation `9b54f451301d18e31cd03aba5b3ec68f23e60e01` (imported free Dirac readout), LeanGaugeDerivation `8a20b61e61a1eb09c62a3105b2cf00675aa9a2b3` (phase/gauge readouts), LeanHiggsDerivation `6149c3c4662e821b7209c5e6116a3234e3a483c1` (scalar sector). None is an imported weak-interaction proof.
- The registered LeanDiracDerivation pin is now an explicit Lake dependency. Its lossless `uniformActionToStandardDirac` and cubical transport matrices supply the free readout used in `ChiralInversion.lean`; C19Core stays pinned at `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`.
- Closest declarations inspected before the proof: `LeanDirac.cubicalStandardAlphaX/Y/Z`, `cubicalStandardBeta`, `uniformActionToStandardDirac`, `uniform_action_to_standard_bijective`, and `freeFermionParity` at Dirac `9b54f45`; `LeanWeakForce.cubicInversion`, `periodic_action_invariant`, and `pullState` at the initial weak repo `62d3145`. The new proof imports the Dirac matrices/readout, composes the three matrices to derive chirality, and proves the missing exchange implication. It does not assume a native-to-spinor intertwiner for site inversion.
- `c19.py before C19Core` was attempted. Its inventory gate stopped on several unregistered neighboring checkouts, so proof discovery is incomplete. Direct source review found `C19Core.Action.substrateC19Potential`, `substrateC19Lagrangian`, `substrateC19Hamiltonian`, and the C19 geometry reversal map. These are imported or generalized below.

## Minimal gates

1. **Native symmetry control.** Prove that exact site-and-bond automorphisms preserve the full action, Hamiltonian, and symmetric-background energy response. An inversion-symmetric state cannot by itself create a parity-odd energy split. This is a control, not weak-force emergence.
2. **Derived chiral readout.** Connect the same native perturbations to the registered Dirac left/right projectors and prove their localization and normalization in the actual C19 readout. Do not insert a chiral selector into the native update.
3. **Candidate asymmetry.** On one freely evolving, occupied background, derive a nonzero left/right difference from the native action and state. Check its parity partner and whether the state was selected by the dynamics rather than hand picked.
4. **Weak interaction gates.** Derive two matter states with the needed flavor and charge assignments, a shared charged-current interaction, its conservation laws, and the low-energy coupling/mediator behavior. Compare the same history and parameters to weak data. These remain open until proved.

No LeanPool project card will claim a weak-force derivation based only on Gate 1. Publication and submission status must reflect the completed gate.

## Latest Gate 2 result

Lean proves that the product of the three registered cubical Dirac transport matrices gives the chiral operator and that the registered free-spinor parity exchanges its left and right projections. The theorem applies directly to `uniformActionToStandardDirac`.

Lean also proves a boundary: native spatial inversion fixes every uniform native field and velocity, but a zero-momentum state in the lossless Dirac readout is not fixed by spinor parity. Therefore the native spatial pullback alone cannot be identified with Dirac parity for every readout state. This is a **scoped obstruction**, not a weak-force result. Gate 2 remains open for an independently derived transformation on the full native phase-space/readout, including its internal cubical orientation and the occupied background.

## Current proof target: necessary internal phase-space inversion

At the registered Dirac pin `9b54f451301d18e31cd03aba5b3ec68f23e60e01`, `cubicalPhaseLower` is the exact velocity-dependent lower coordinate, `cubicalPhaseReadout` is a bijection at nonzero mass, and `cubicalStandardBeta` is the degree grading of the eight-corner incidence construction. The incoming native data are a two-component position and velocity in the *uniform vacuum tangent*; the only spatial coordinate is continuum momentum. C19Core remains `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`. The proof will determine the unique position/velocity transformation required for the readout to intertwine momentum reversal and Dirac parity, and test whether pure site inversion already equals it. This is a necessary free-sector readout condition, not an independently selected native parity action or an occupied interacting history.

### Lean result

`InternalInversion.lean` proves that the eight-corner degree grading reverses all three incidence directions and intertwines the free cubical Hamiltonian at opposite momenta. In both registered flavor copies it swaps the chiral projections. For nonzero mass, the lossless readout uniquely determines the internal phase-space transformation compatible with this grading. Lean gives its position and velocity formulas, proves it is an involution, and proves it commutes with the free rest oscillator. At rest the new position is `i × old velocity / mass`, and the new velocity is `−i × mass × old position`.

This required transformation was **reconstructed from the readout**. The native site inversion is still only a site relabeling, and the zero-momentum counterexample from the previous result proves that relabeling alone cannot produce the internal transformation. The exact bridge from freely evolving Ψ–χ fields on an occupied background to this cubical orientation remains open. No chiral weak response or interaction has been inferred.

## Current proof target: symbolic response without choosing a background

Use C19Core `Action.substratePotential`, `Differential.stateLine`, and `Variation.substratePotentialFirstVariation` at the unchanged Core pin `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`. Reuse `LeanWeakForce.potential_invariant` and the concrete `cubicInversion` from weak revision `26f38a91e78b13812e63e35493e74c583deb30fc`. For arbitrary finite periodic Ψ–χ states `b`, arbitrary perturbations `d`, and real amplitude `eps`, derive the exact difference between the action response to `d` and its inverted partner. Prove it vanishes whenever `b` is inversion symmetric, flips sign when the background is inverted, and isolate which action terms can respond to a matter-only perturbation. The paired perturbations are native parity partners; calling them physical left/right states requires the still-open occupied Dirac readout bridge. No fitted background or numerical evolution enters this proof.

### Lean result

`SymbolicResponse.lean` proves the exact finite-amplitude identity `odd response at b = response at b − response at inverted b`, and proves that it reverses sign with the background and is zero for an inversion-symmetric background. The same relation is proved for the action's first variation using derivative uniqueness. For a matter-only perturbation at arbitrary Ψ and χ, the first variation is exactly a local density pairing plus a directed-bond pairing between the background wedge difference and the perturbation's Ψ–χ wedge difference. The χ spring has zero *direct first-order* Ψ variation. If the background Ψ–χ wedge is equal at a bond's endpoints, that bond's direct first-order matter response is zero.

This is a structural necessary-condition result, not a proof of a nonzero physically admitted parity split. A local density imbalance can enter the first bracket; a neighbor-dependent response requires a varying wedge. Neither condition alone proves a stable chiral state, a particular phase ratio, or a weak current. The native parity-paired disturbances are not yet identified with interacting left/right Dirac modes.

## Current gate: occupied native field to free chiral readout

At unchanged C19Core `c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7` and LeanDirac `9b54f451301d18e31cd03aba5b3ec68f23e60e01`, check whether the registered free transverse readout can extend to a Ψ-occupied state before interpreting a native mirror response as left/right. Closest declarations are `LeanDirac.uniform_transverse_potential_expansion` and `periodic_full_native_tangent_sector_is_action_invariant`; both are about Ψ = 0 with uniform axial χ. The current action's `substrateSitePotential` and `substratePotential` provide the occupied comparison. Prove the exact response of two equal-size native polarization perturbations around a symbolic positive Ψ density, with the full C19 bonds included. If the transverse responses cease to be degenerate, the existing free Dirac intertwiner does not automatically supply an occupied chiral readout. This is an obstruction to reuse of that free theorem, not a no-go for all possible dressed readouts or a claim of weak-force emergence. Discovery preflight was attempted and stopped at unrelated missing registry project `GravityNewtonShell`; exact pinned sources were inspected directly.

### Lean result and remaining gate

`OccupiedPolarization.lean` proves a positive-density Ψ-occupied state exists for every nonzero symbolic amplitude `p`. For two equal-size uniform transverse perturbations, the exact difference of centered second potential responses is `2 * card(Site) * p² * e²`, strictly positive when `p` and the probe amplitude `e` are nonzero. χ's starting amplitude `r` stays symbolic, and all native C19 area and spring bonds are included; they vanish on this spatially uniform comparison. Thus the two identical scalar channels used by the registered zero-Ψ free Dirac tangent theorem cannot be transferred unchanged to this occupied state. The same occupied state is inversion symmetric, so its native mirror-paired response is exactly zero. Neither calculation identifies these two polarizations with interacting left/right states.

The requested occupied native-to-chiral bridge and nonzero left/right response **did not close**. The precise next gate is an action-derived occupied tangent/readout, including the matter-dependent Hessian, live χ response, and a compatible four-component chiral interpretation on one freely evolving history. Then evaluate the response difference of those derived states. The uniform example is a counterexample to universal transfer of the free theorem, not an obstruction to every nonuniform or dressed background.
