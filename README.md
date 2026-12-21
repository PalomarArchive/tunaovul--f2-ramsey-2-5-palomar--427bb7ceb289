# The binary subspace Ramsey number R(2,5) = 8

This [Palomar](https://palomar-registry.org/) entry proves **$R(2,5)=8$** in Lean.
Every red-blue colouring of the nonzero vectors of $\mathbb F_2^8$ forces
a red plane or a blue subspace of dimension five. In dimension seven some
colouring avoids both. This answers the first open finite case in Section 3.5
of the report of BIRS workshop 25w5364, *Finite Geometry and Ramsey Theory*
(September 2025). The answer to “Is $k_{\min}(8)=6$?” is yes.

No human expert has checked this work. The lower bound $R(2,5)\ge 8$ is
elementary and not new. We found no earlier upper bound of
eight in a search on 18 December 2026. We did not use MathSciNet, had
incomplete citation lists and usually read only the relevant statements.
We saw only the abstract of Stolk’s 2024 thesis *Vector Space Ramsey Numbers*.

## Statement

In `SubspaceRamsey.ramsey_two_five`, $A$ is an arbitrary
`Finset (Fin n → ZMod 2)`. For $n=8$ every such $A$ satisfies at least
one of the following conditions.

- Some two-dimensional subspace has every nonzero vector in $A$.
- Some five-dimensional subspace has every nonzero vector outside $A$.

For $n=7$ the theorem negates that universal statement. Both alternatives
ignore zero, so $A$ may contain it. The red vectors are the nonzero members
of $A$. Every other nonzero vector is blue.

## The workshop question

The report asks for the least $k$ such that some sum-free set in
$\mathbb F_2^n$ meets every $k$-dimensional subspace. This is $k_{\min}(n)$.
A plane has three nonzero vectors $x,y,x+y$. Hence the red set avoids red
planes exactly when it is sum-free, meaning that the sum of any two of
its members lies outside the set. Avoiding blue five-dimensional subspaces
means that the red set meets every five-dimensional subspace.

The dimension-eight result therefore rules out $k\le 5$, since every
five-dimensional subspace contains a subspace of each such dimension.
For the reverse bound, pull back the red set in dimension seven along a
surjective linear map from dimension eight. Its inverse image is sum-free.
Every six-dimensional subspace maps to a space of dimension at least five,
so it meets the inverse image. This explains the workshop formulation.
Lean states the two colouring results directly.

## Proof

Suppose a sum-free set of $a$ red points in dimension eight meets every
five-dimensional subspace. Choose a hyperplane with as few red points as
possible and call their number $b$. Summing powers of the Fourier coefficients
of the red set gives the bound

$$b(256-a)\le a(128-a).$$

This forces $b\le 21$. The argument in `R25.boundSeven` shows that the
hyperplane contains exactly 21 red points, including five that sum to zero.
Those five span a four-dimensional space. Each of its eight cosets outside
the hyperplane contains at most five red points. Thus $a\le 61$, which
contradicts the displayed inequality with $b=21$.

In dimension seven, `R25.witness` gives 24 red points. Lean checks that
their pairwise sums avoid the red set. Every five-dimensional subspace is
the common kernel of two linear forms. For each form the certificate gives
five red points in its kernel whose sum is zero. The other form cannot take
the value one on all five, so some red point belongs to both kernels.

## Layout

| Module | Role |
| --- | --- |
| `Challenge` | States the theorem using only Mathlib. |
| `Solution` | Applies `R25.R₂_2_5` after accounting for zero. |
| `R25` | Imports the development through `R25.R25`. |
| `Base`, `Fourier`, `Sections` and `Weights` | Develop the bounds for hyperplane sections. |
| `Tables`, `Pieces` and `Chart` | Bound the red points in cosets of the four-dimensional space. |
| `Upper` | Proves the dimension-eight assertion. |
| `Certificate` and `R25.R25` | Verify the dimension-seven example and combine both bounds. |

## Checking

The package uses Lean v4.35.0 and Mathlib v4.35.0. Run

```bash
lake exe cache get
lake build
```

`Challenge` has one intentional proof placeholder. `Solution` proves the same
statement in a separate target. To inspect its axioms, compile a separate file
containing

```lean
import Solution
#print axioms SubspaceRamsey.ramsey_two_five
```

Comparator permits only `propext`, `Classical.choice` and `Quot.sound`.
Submissions to Palomar go through https://submit.palomar-registry.org/.

## Source and port

The [public source](https://github.com/tunaovul/f2-subspace-ramsey-bounds/tree/897ed5255f305380470e28fb0725d67282c6a2dc)
contains the [written proof](https://github.com/tunaovul/f2-subspace-ramsey-bounds/blob/897ed5255f305380470e28fb0725d67282c6a2dc/SMALL.md)
and the Lean v4.33.1 theorem `check_25`. GPT-6.3 Astra found the proof,
wrote the text and formalized the result. Claude reviewed an earlier
computer-assisted argument and rebuilt the Lean proof. GPT-6.3 Astra
(Codex CLI) ported the ten modules, updated conditional lemmas and replaced
the Boolean colouring interface with the finite set statement.

The lower bound is related to the work of
[Brouwer, Bruen and Wehlau (1996)](https://doi.org/10.1006/jcta.1996.0010).
The data of [Khatirinejad and Lišonek (2006)](https://doi.org/10.1007/s10623-005-2140-y)
include the 24-point example up to a change of coordinates.

## Licence

The code is available under the Apache License 2.0. See `LICENSE`.
