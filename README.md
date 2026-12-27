# LeanWeakForceDerivation

Lean 4 research toward testing whether the weak interaction can arise from the unchanged C19Core action. The current formal result is a **spatial symmetry control**, not a weak-force derivation.

The project imports [C19Core](https://github.com/gpartin/C19Core) at the exact revision recorded in `lakefile.toml`. `LeanWeakForceDerivation.NativeParity` proves that any site-and-directed-bond automorphism preserving incidence and weights leaves the full native potential, kinetic energy, Lagrangian, and Hamiltonian unchanged. It includes the chi spring and wedge-area coupling. Thus a parity-symmetric configuration of this action cannot acquire a parity-odd **energy difference solely from relabeling the lattice**. This does not rule out a dynamically selected asymmetric state or establish parity properties of a derived chiral readout.

The next required gate is a native-to-Dirac readout of matched left/right disturbances on one freely evolving, occupied background. A claim of weak-force emergence would additionally require a charged-current interaction, particle/flavor assignments, conservation laws, and a measured low-energy coupling. None is established here. See `PLAN.md`.

Build with `lake build`. The root module is `LeanWeakForceDerivation`.

Source: MIT. C19Core is a pinned dependency and retains its own copyright notice.
