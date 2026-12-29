# Notes on the formalization of Rubinstein (1982)

A. Rubinstein, *Perfect Equilibrium in a Bargaining Model*, Econometrica 50(1), 97–109.
These notes list what the paper leaves implicit, what had to be corrected, and what the Lean
file proves beyond the paper. No human has reviewed them yet.

## Corrections

1. **Continuity (A-4) must hold in both directions.** As printed, (A-4) says that a limit of
   outcomes at least as good as a fixed one is at least as good. The proofs of Propositions 2
   and 3 also use the reverse direction, for outcomes that are no better than a fixed one.
   With the printed form alone the Theorem is false (`printed_theorem_fails`): `Δ₁` can be
   the two-point set {2/5, 13/20}, and both points are perfect equilibrium partitions.
   The corrected assumption is the field `lower` of `Axioms`.
2. **Conclusion 1 (1) needs c₂ ≤ 1.** For c₁ > c₂ the only equilibrium partition is
   min(c₂, 1). With c₁ = 3 and c₂ = 2 it is 1, not 2 (`printed_conclusion1_fails`). In
   Conclusion 1 (2) the lower end of the interval is min(c, 1) for the same reason.
3. **A discounting factor of 1 violates (A-2)** (`discount_one_violates_time`). Family II and
   Conclusion 2 allow it, so Conclusion 2 is not a direct application of the Theorem. It is
   still true: `main_theorem_weak` covers it as long as the other factor is below 1.
4. **Sign in the example of delayed agreement (§6, p. 108).** The text asks for
   ε(s¹) ≥ s¹ − c. The construction needs ε(s¹) ≤ s¹ − c, which is also what the definition of
   ε on p. 107 says. The final restriction should read ε(x₀) ≥ 2c, not x₀ ≥ 2c, and the
   partition that both players prefer to reach at once is ε(x₀), not 1 − ε(x₀).

## Assumptions and cases that the paper leaves implicit

1. **Perpetual disagreement.** The sets A and B are defined through the agreed partition, and
   the proofs of Lemmas 1–4 use the partition and date of a continuation. This needs the fact
   that every perfect equilibrium ends in agreement. It is proved as
   `IsPerfect.exists_agree`, from continuity and the impatience of one player.
2. **Section 4 assumes only (A-1) and (A-2).** Assumption (A-2) says nothing about a player
   whose portion is zero, and the previous item uses continuity. The Lean proofs of Lemmas
   1–4 therefore use (A-4) too. We have not decided whether the lemmas can fail without it.
3. **Bargaining costs.** The paper gives no sign for cᵢ. Assumption (A-2) requires cᵢ > 0. The
   Lean statements allow cᵢ ≥ 0.
4. **Rank of perpetual disagreement.** The formulas for families I and II cover agreements
   only. `IsFixedCost` and `IsDiscounting` add that disagreement is never better than an
   agreement, and is worse than one with a positive portion. The rank against a zero portion
   stays open, so the results hold for every such completion.
5. **Stationarity (A-3).** The printed (A-3) compares dates one period apart. The paper then
   uses the notation (r, T) ≿ (s, 0) for all gaps T. The definition of perfect equilibrium
   restarts the clock after each rejection, so the Theorem itself never uses (A-3). The link
   with Nash equilibrium in subgames does, and takes the full reading as the hypothesis
   `ShiftInvariant`. Both families satisfy it.

## Modeling choices

1. Player 1 is `TwoPlayer.row` and player 2 is `TwoPlayer.col`, as in the library.
2. A strategy is a pair of functions on lists of rejected offers. The paper's sets F and G
   keep only the coordinates of the right parity. The other coordinates are never read.
3. No structure of the library fits the game directly. `ExtensiveGame` is a finite tree with
   real payoffs, and `RepeatedGame` has simultaneous moves and discounted sums. Each subgame
   is instead linked to `TwoPlayerGame` and `StrategicGame`, whose Nash equilibrium is reused
   (`bargainingGame`, `isNash_iff`, `IsPerfect.nash_subgame`).
4. The library's sign rule asks for the names `payoff` or `cost`. Preferences here are ordinal
   relations, so `R a b` means that `a` is at least as good as `b`. The library game has
   payoffs in ranked outcomes, where larger is better.
5. Lemmas 1 and 2, and Lemmas 3 and 4, are mirror images. Each pair is proved once for a
   generic starting player, then stated in the paper's form.

## Beyond the paper

1. `main_theorem_weak`: delay may be costless for one of the two players.
2. Conclusion 2 does not need a strictly positive discounting factor.
3. In the example of delayed agreement, the weak inequality ε(x₀) ≥ 2c is enough.

## Small misprints

- Proof of Lemma 3, case A: (b, 2) ≻₂ (a, 1) should be (b, 1) ≻₂ (a, 0), as in the statement.
- Proof of Proposition 3: the indifference for x₂ belongs to player 1, not to player 2.
- Proof of Proposition 4: the chosen a may equal the supremum s, so a ≤ s replaces a < s.
- Family I, p. 101: the first cost term should carry t₁.

## Not formalized

- The remarks on generalized models with preferences that change over time (pp. 101 and 103).
- The comparative statics in the remark after Conclusion 2.

## Report files

The generator puts the summary of results in a table that cannot break across pages, so its
last rows fell off the page. In `AUDIT_REPORT.tex` that one table was changed by hand from
`tabularx` to `longtable`. Running the generator again undoes this change.
