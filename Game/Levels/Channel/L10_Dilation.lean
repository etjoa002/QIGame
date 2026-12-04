import Game.Levels.Channel.L09_Joint

World "Channel"
Level 10
Title "Dephasing from a unitary"

Introduction "
The closing level of this world. Ignore the environment: take $\\operatorname{tr}_2$ of the joint state.

The partial trace needs the traces of the four environment operators of level 9:

`trace_P0 : trace P0 = 1` and `trace_P1 : trace P1 = 1`

`trace_P0_X : trace (P0 * X) = 0` and `trace_P1_X : trace (P1 * X) = 0`

The last two say that the off-diagonal matrices of level 9 have no diagonal entry: the
two records of the environment, $|0\\rangle$ and $|1\\rangle$, are orthogonal.
Factors `1` and `0` in front of operators will appear, and the zero terms they leave.
Removing them is routine, the work of `tidy`, as in level 6. By hand the step needs
`one_smul` and `add_zero`, which you have, and two new rules:
`zero_smul : 0 • A = 0` and `zero_add : 0 + A = A`.

You supply the initial state $\\sigma$ of the environment. The level asks for a pure state:
Hermitian, equal to its own square, and of trace one. A Hermitian matrix equal to its own
square is a projector, and trace one makes it the projector onto a single normalised
vector. These three conditions need no notion of positivity.
"

namespace QI

/-- Dephasing is a unitary interaction with an environment qubit in a pure state, followed by the partial trace. -/
Statement dilation :
    ∃ σ : Op, σᴴ = σ ∧ σ * σ = σ ∧ trace σ = 1 ∧
      ∀ ρ : Op, tr₂ (CNOT * (ρ ⊗ σ) * CNOTᴴ) = dephase ρ := by
  Hint "Supply the state of the environment. It is the one on the second factor in `CNOT_env` of level 8."
  Hint (hidden := true) "Type `use P0`."
  use P0
  Hint (hidden := true) "Four statements are joined by \"and\". Split off the first. Type `constructor`."
  constructor
  Hint (hidden := true) "The first statement says that this state is Hermitian. That is a rule you own. Type `exact P0_adjoint`."
  exact P0_adjoint
  Hint (hidden := true) "Three statements remain, joined by \"and\". Split off the next. Type `constructor`."
  constructor
  Hint (hidden := true) "This statement says that the state equals its own square, a rule you own. Type `exact P0_sq`."
  exact P0_sq
  Hint (hidden := true) "Two statements remain, joined by \"and\". Split off the next. Type `constructor`."
  constructor
  Hint (hidden := true) "The trace of this state is one. Type `exact trace_P0`."
  exact trace_P0
  Hint (hidden := true) "The main claim remains, for every `ρ`. Fix one. Type `intro ρ`."
  intro ρ
  Hint "Replace `CNOTᴴ` by `CNOT` and insert the joint state of level 9. The two results are `CNOT_adjoint` and `joint`."
  Hint (hidden := true) "Type `rw [CNOT_adjoint, joint]`."
  Branch
    rw [CNOT_adjoint]
    Hint "The next rule is `joint`, the last of this step."
    Hint (hidden := true) "Type `rw [joint]`."
    rw [joint]
  rw [CNOT_adjoint, joint]
  Hint "The partial trace of a sum of four terms: `ptrace_add`, once for each of the three plus signs."
  Hint (hidden := true) "Type `rw [ptrace_add, ptrace_add, ptrace_add]`."
  Branch
    rw [ptrace_add]
    Hint "The next rule is `ptrace_add`; two rules of this step are left."
    Hint (hidden := true) "Type `rw [ptrace_add]`."
    rw [ptrace_add]
    Hint "The next rule is `ptrace_add`, the last of this step."
    Hint (hidden := true) "Type `rw [ptrace_add]`."
    rw [ptrace_add]
  rw [ptrace_add, ptrace_add, ptrace_add]
  Hint (hidden := true) "Each term is a tensor product: use `ptrace_kron`, four times. Type `rw [ptrace_kron, ptrace_kron, ptrace_kron, ptrace_kron]`."
  Branch
    rw [ptrace_kron]
    Hint (hidden := true) "Go on with `ptrace_kron`. Type `rw [ptrace_kron]`."
    rw [ptrace_kron]
    Hint (hidden := true) "Go on with `ptrace_kron`. Type `rw [ptrace_kron]`."
    rw [ptrace_kron]
    Hint (hidden := true) "Go on with `ptrace_kron`. Type `rw [ptrace_kron]`."
    rw [ptrace_kron]
  rw [ptrace_kron, ptrace_kron, ptrace_kron, ptrace_kron]
  Hint (hidden := true) "Evaluate the four traces in the order in which they stand, with the four rules of the introduction. Type `rw [trace_P0, trace_P0_X, trace_P1_X, trace_P1]`."
  Branch
    rw [trace_P0]
    Hint (hidden := true) "Go on with `trace_P0_X`. Type `rw [trace_P0_X]`."
    rw [trace_P0_X]
    Hint (hidden := true) "Go on with `trace_P1_X`. Type `rw [trace_P1_X]`."
    rw [trace_P1_X]
    Hint (hidden := true) "Go on with `trace_P1`. Type `rw [trace_P1]`."
    rw [trace_P1]
  rw [trace_P0, trace_P0_X, trace_P1_X, trace_P1]
  Hint (hidden := true) "The populations carry the factor `1` and the coherences the factor `0`. Removing those factors, and the zero terms that result, is routine. Type `tidy`."
  tidy
  Hint (hidden := true) "Unfold the definition of `dephase` and compare the two sides. Type `rw [dephase_def]`."
  rw [dephase_def]

end QI

Conclusion "
Dephasing is unitary evolution of the qubit together with an environment, seen by someone
who has only the qubit. Level 9 showed that the coherence is still there in the pair; this
level shows that the qubit alone has none. That is decoherence in its smallest example.

Every channel on a finite-dimensional system can be written in this way, with a large
enough environment in a pure state and a suitable unitary: this is the Stinespring
dilation, which the game does not prove. Your choice was not forced: $P_1$ is another pure
state that works. The equality of the two maps alone holds for every $\\sigma$ of trace one with
$\\operatorname{tr}(\\sigma X) = 0$, pure or mixed; a mixed one does not satisfy the condition
$\\sigma^2 = \\sigma$ that this level asks for.

What the level proves in Lean is the three equations for $P_0$ and the equality of the two
maps for every $\\rho$. Said in words only: that density operators are positive and the maps
of level 2 completely positive, that the three equations describe exactly the pure
states, and that `CNOT` is unitary (level 7 together with `CNOT * CNOT = 1`).
"

NewTheorem QI.joint QI.trace_P0 QI.trace_P1 QI.trace_P0_X QI.trace_P1_X QI.zero_smul QI.zero_add

open QI
