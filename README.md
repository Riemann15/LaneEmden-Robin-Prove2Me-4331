# Lane–Emden Robin boundary phase-plane formalization

Research source: Rafik Zeraoulia, *Symmetry breaking for the planar Lane–Emden
equation with Robin boundary conditions*, Nonlinear Analysis: Real World
Applications 95 (2027), article 104752, DOI: 10.1016/j.nonrwa.2026.104752.

This is a **draft** Lean 4.33.1 port prepared for remote verification before
private Prove2Me submission. The Lean compiler was not available during
preparation; no successful kernel check is claimed yet.

Modules:
- PhasePlane: F, phase vector field, zero locus, quotient differentiation,
  Robin residual and derivative of F.
- Barrier: Proposition 4.1 polynomial/exponential estimates, strict contact
  velocity, ODE fencing comparison, midpoint negativity.
- Crossings: generic intermediate value argument and conditional two-zero
  result in the q-coordinate.

The compact-interval polynomial certificates use exact rational Bernstein
coefficients. They are verified as polynomial identities and positivity
inequalities by Lean, rather than accepted as floating-point tests.

The final theorem requires a continuous phase ratio H, its scalar ODE on the
specified positive interval, initial comparison and initial positivity,
and positivity at q=1. These are not yet derived from a radial Lane–Emden
solution. This package does not establish radial profile existence, endpoint
asymptotics, nondegeneracy/simple crossings, the spectral ODE or the
Crandall–Rabinowitz bifurcation theorem. Those are subsequent milestones.
No material is submitted to Prove2Me by this package.

Run the GitHub Actions workflow in a private repository. Do not run
`lake exe cache get` locally if disk space is limited. On successful CI,
retrieve the artifact and then prepare split private Prove2Me submissions.
