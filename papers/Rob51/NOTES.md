# Notes on assumptions and differences

Paper: Julia Robinson, *An Iterative Method of Solving a Game*, Annals of Mathematics 54(2) (1951), 296–301.
The Lean file is `Rob51.lean`.

## Choices made in the model

- **Finite, nonempty sets of rows and columns.** The paper has an $`m \times n`$ matrix. The Lean statements allow any
  finite index sets. Nonemptiness is not a hypothesis of the theorem: each step picks a row and a column, so it follows.
- **Payoff sign.** The library's zero-sum game is written as a cost for its first player. The column player, who pays
  $`a_{ij}`$, is therefore the library's minimizer and the row player its maximizer.
- **Value.** The paper defines $`v`$ from a solution. The Lean value is the maximin over mixed strategies. Two lemmas show
  that every solution attains it, and the library's minimax theorem gives a solution.
- **Two rules in one statement.** The paper says that its proofs work for both definitions of a vector system. Each lemma
  is proved for an arbitrary rule, which is either the simultaneous or the alternating one. The alternating rule updates
  $`U`$ first, as in the paper.
- **The bound $`a`$.** The paper takes $`a = \max |a_{ij}|`$. Lemmas 2 and 3 hold for any $`a`$ with $`|a_{ij}| \le a`$.
- **Division by $`t = 0`$.** Lean sets $`c / 0 = 0`$. This has no effect on limits, and other statements assume $`t > 0`$.

## Points left implicit in the paper

- **Last display (p. 301).** It prints $`\min V(t)/t`$ instead of $`\min U(t)/t`$. The printed line is false in general.
  `last_display_min_V_false` gives a $`2 \times 1`$ game where the quotient is always $`0`$ and the value is $`1`$.
- **Explicit threshold in Lemma 4.** The proof claims the strict inequality for all $`t \ge 8at^*/\varepsilon`$ but treats
  only $`t > t^*`$. The times $`0 < t \le t^*`$ are easy. At $`t = 0`$ the claim fails for the zero matrix, since it reads
  $`0 < 0`$. Lemma 4 itself is not affected. This remark was checked by hand only; the Lean proof uses a slightly later
  threshold.
- **Extending a restricted path.** The paper extends the path for the smaller matrix beyond time $`t^*`$. The Lean
  induction uses a version of Lemma 4 for paths that follow the rule up to a finite time, so no extension is needed.
- **Deleting a column.** The paper writes out the deletion of a row only. Both cases are proved.

## Beyond the paper

- The condition $`\min U(0) = \max V(0)`$ is not needed for the theorem (`main_theorem_of_step`). Lemmas 3 and 4 do use it.
- The theorem implies that every finite zero-sum game has the fictitious play property defined in GameTheoryLib
  (`hasFictitiousPlayProperty`).

## Not covered

- The remark that the alternating rule seems to converge faster in numerical examples is an observation, not a claim to
  prove. No rate of convergence is stated.
- The remark that the two bounds need not become equal is not formalized.
- Footnote 2, on a problem from the RAND series, is not formalized.

One colleague has read the audit report. No human has checked the Lean file against the paper.
