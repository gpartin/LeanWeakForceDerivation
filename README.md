# LeanWeakForceDerivation

Lean 4 research toward testing whether the weak interaction can arise from the unchanged C19Core action. The current formal results are a **spatial symmetry control and a derived free-spinor chirality identity**, not a weak-force derivation.

The project imports [C19Core](https://github.com/gpartin/C19Core) at the exact revision recorded in `lakefile.toml`. `LeanWeakForceDerivation.NativeParity` proves that any site-and-directed-bond automorphism preserving incidence and weights leaves the full native potential, kinetic energy, Lagrangian, and Hamiltonian unchanged. It includes the chi spring and wedge-area coupling. Thus a parity-symmetric configuration of this action cannot acquire a parity-odd **energy difference solely from relabeling the lattice**. This does not rule out a dynamically selected asymmetric state or establish parity properties of a derived chiral readout.

The project also imports the registered LeanDiracDerivation pin. `ChiralInversion.lean` derives chirality from its three cubical transport matrices and proves that its free-spinor parity exchanges left and right. The same proof shows why **native site inversion alone is insufficient**: it fixes a uniform field and velocity, while the lossless zero-momentum Dirac readout contains parity-changing states. The missing full phase-space and internal-orientation bridge remains open.

`InternalInversion.lean` identifies the exact free-sector internal transformation required to bridge that gap: the cube's even/odd corner grading reverses oriented incidence, and its lossless position/velocity readout has a unique compatible parity map. Lean proves its explicit motion formula and free rest-evolution covariance. This map is a **necessary derived readout transformation**, not a claim that the native Ψ–χ update selects it on an occupied background.

`SymbolicResponse.lean` gives the exact native response difference for arbitrary Ψ–χ states and mirror-paired disturbances, with no background fitted. It vanishes on inversion-symmetric states. For a matter-only perturbation the direct first-order response consists of a local density term and a neighbor-dependent wedge-area term; χ's spring has no direct first-order Ψ contribution. A varying background wedge is necessary for that neighbor channel. This is not yet a left/right weak-interaction measurement.

`OccupiedPolarization.lean` checks the attempted transfer of the existing free Dirac readout into a positive-density state. The full C19 potential gives two equal-size transverse probes a centered-curvature difference of `2 * card(Site) * p² * e²` for nonzero occupied amplitude `p`; χ amplitude remains symbolic. The identical-channel free-vacuum tangent argument therefore cannot simply be reused on this occupied state. Its native mirror response is zero by spatial inversion. This scoped obstruction does not exclude a newly derived dressed chiral readout.

`OccupiedTangent.lean` and `OccupiedMixedTangent.lean` derive the exact Ψ-to-χ mixed variation of the unchanged full action for any finite occupied state, including onsite and C19 area terms. They apply it to the registered free Dirac tangent embedding. Its first zero-momentum transverse mode, which has no χ tangent in vacuum, sources χ on a uniform occupied state by `2pr` per site when the matter amplitude `p` and axial χ amplitude `r` are nonzero. This is a necessary failure of that *unchanged Ψ-only free embedding* to close on this occupied state, not a failure of all possible dressed modes or a left/right weak interaction. The uniform test state is an action-level control, not a freely evolved radiation background.

`OccupiedOrbitTangent.lean` strengthens that control to an exact freely evolving occupied periodic history: Ψ has density one everywhere, χ turns, and the same registered free Dirac zero-mode direction produces a nonzero next-layer χ response. The exact first derivative is `-2/19` at each site, so the old Ψ-only readout is not closed on this history. `OccupiedCoupledBlock.lean` derives the reciprocal real radial force subblock and its exact higher-order remainders. The history is an analytic occupied control; it does not identify CMB radiation, a dressed electron, or a weak interaction.

The next required gate is a native-to-Dirac readout of matched left/right disturbances on one freely evolving, occupied background. A claim of weak-force emergence would additionally require a charged-current interaction, particle/flavor assignments, conservation laws, and a measured low-energy coupling. None is established here. See `PLAN.md`.

Build with `lake build`. The root module is `LeanWeakForceDerivation`.

Source: MIT. C19Core and LeanDiracDerivation are pinned dependencies and retain their own copyright notices.

[Support independent mathematical research](https://emergentphysicslab.com/sponsor)
