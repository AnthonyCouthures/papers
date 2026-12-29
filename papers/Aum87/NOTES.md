# Aum87: assumptions and differences from the paper

No human has reviewed these notes or the Lean file yet.

**Model.** The game is `StrategicGame N ℝ` from GameTheoryLib (higher payoff is better). The library
has no information partitions for strategic games, so `InformationSystem` is new. Its correlated
equilibrium is a condition on a law, while Definition 2.1 is about a random action profile.
`isCEDistribution_iff` proves that the two agree.

**Implicit or missing in the paper**

1. *Cells of probability zero.* Section 3 conditions on information cells without excluding cells of
   prior probability zero. Here Bayes rationality requires nothing at such cells. This is the weakest
   hypothesis for the Main Theorem. In Section 4(d) the same gap affects suggestions of probability
   zero, so the converse is proved with a state space where every state has positive probability.
2. *Common knowledge.* Section 4(h) restricts the model to the smallest common knowledge event that
   contains the true state. This needs that event to have positive probability. The Lean theorem
   assumes that the true state does, and its conclusion is about the conditional law of actions.
3. *Footnote 14 is false as stated.* It says that every correlated equilibrium of a two-person
   zero-sum game is a convex combination of pairs of optimal strategies. `footnote14_counterexample`
   refutes this with a 4 × 4 game, and `footnote14_corrected` proves a weaker statement that holds.
   The Main Theorem does not use the footnote. F. Forges, *Correlated Equilibrium in Two-Person
   Zero-Sum Games*, Econometrica 58(2), 1990, p. 515, is on this subject; it was not consulted.

**More general than the paper.** Players, actions and states may be infinite in number. Only the
support of the prior must be finite. The Main Theorem follows from a version with distinct priors
(Section 5).

**Not formalized.** General probability measures on infinite state spaces (Section 4(c), which the
paper also leaves open). The remarks that the paper states without proof: Figure 5 lies outside the
convex hull of the Nash equilibria, the set of correlated equilibrium distributions is compact and
convex, mixed actions (Section 4(f)), subjective equilibria in games without weakly dominated actions
(Section 5), and the three-person game of Figure 9 (Section 6).
