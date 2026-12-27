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
