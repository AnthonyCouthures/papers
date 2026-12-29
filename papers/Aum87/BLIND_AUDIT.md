# Blind LaTeX Audit (Aum87)

A separate AI session wrote this translation from the Lean code with all comments removed. It had no access to the paper. The formalizing session then compared it with the paper, shortened it and added Section 5. No human has checked it against the paper. Lean names appear in parentheses.

## 1. Definitions

A game $G$ has players $i \in N$, action sets $S^i$ and payoffs $h^i : S \to \mathbb{R}$ with $S = \prod_i S^i$. The sets $N$ and $S^i$ may be infinite. All probability laws have finite support, so all expectations are finite sums.

- **Subjective correlated equilibrium** (`IsSubjectiveCE`): a set $\Gamma$, one law $p^i$ on $\Gamma$ per player, and a map $f : \Gamma \to S$ such that $E_{p^i} h^i(f^{-i}, g) \le E_{p^i} h^i(f)$ for each $i$ and each $g = \varphi \circ f^i$ with $\varphi : S^i \to S^i$.
- **Correlated equilibrium** (`IsCE`): the same with a single law $p$ for all players.
- **Correlated equilibrium distribution** (`IsCEDistribution`): the law of $f$ under $p$, for some correlated equilibrium on a finite set $\Gamma$.
- **Information system** (`InformationSystem`): a set $\Omega$ of states and, for each player, a prior $p^i$, a partition $\mathcal{P}^i$ of $\Omega$ and an action function $s^i : \Omega \to S^i$ that is constant on the cells of $\mathcal{P}^i$.
- **Bayes rational at a state** (`IsRationalAt`): if the cell $P$ of $\omega$ in $\mathcal{P}^i$ has $p^i(P) > 0$, then for every action $a \in S^i$

```math
E_{p^i}\bigl(h^i(s^{-i}, a) \mid P\bigr) \le E_{p^i}\bigl(h^i(s) \mid P\bigr).
```

  Nothing is required when $p^i(P) = 0$.
- **Common prior** (`HasCommonPrior`): $p^i = p$ for each $i$.
- **Common knowledge of an event at a state** (`IsCommonKnowledgeAt`): the event contains the cell $M(\omega)$ of $\omega$ in the finest partition that is coarser than every $\mathcal{P}^i$ (`publicCell`).
- **Equilibrium with explicit information** (`IsCE1974`): a law $p$ on $\Gamma$ and partitions $\mathcal{J}^i$ such that $f^i$ is $\mathcal{J}^i$-measurable and no $\mathcal{J}^i$-measurable deviation raises $E_p h^i(f)$.

## 2. Main Formalized Statements

- **Equivalence with the condition on laws** (`isCEDistribution_iff`): $\mu$ is a correlated equilibrium distribution if and only if $E_\mu h^i(s^{-i}, \varphi(s^i)) \le E_\mu h^i(s)$ for all $i$ and all $\varphi : S^i \to S^i$.
- **Linear inequalities** (`proposition_2_3`): in a finite two-person game, a law $(p_{jk})$ on action pairs is a correlated equilibrium distribution if and only if, for all $j, q$ and all $k, r$,

```math
\sum_k (h^1_{jk} - h^1_{qk})\, p_{jk} \ge 0, \qquad \sum_j (h^2_{jk} - h^2_{jr})\, p_{jk} \ge 0.
```

- **Interim and ex ante optimality** (`InformationSystem.isRational_iff_exAnte`): all players are Bayes rational at all states if and only if $E_{p^i} h^i(s^{-i}, g) \le E_{p^i} h^i(s)$ for each $i$ and each $\mathcal{P}^i$-measurable $g$.
- **Main Theorem** (`mainTheorem`): with a common prior $p$, if all players are Bayes rational at all states, the law of $s$ under $p$ is a correlated equilibrium distribution.
- **Distinct priors** (`mainTheorem_subjective`): with arbitrary priors, the same hypothesis makes $s$ a subjective correlated equilibrium.
- **Converse** (`converse`): every correlated equilibrium distribution is the law of $s$ in some information system with finitely many states, a common prior that is positive at every state, and Bayes rational players.
- **Explicit information** (`isCEDistribution_iff_1974`): the laws of equilibria with explicit information are exactly the correlated equilibrium distributions.
- **Common knowledge** (`mainTheorem_commonKnowledge`): with a common prior $p$ and $p(\omega) > 0$, if it is common knowledge at $\omega$ that all players are Bayes rational, the law of $s$ under $p(\cdot \mid M(\omega))$ is a correlated equilibrium distribution.

## 3. Concrete Games

**Chicken** (`chicken`). Three equally likely states with action pairs (top, left), (top, right) and (bottom, left). The row player sees only whether the third state holds, and the column player only whether the second does. Both players are Bayes rational at all states (`chicken_isRational`). The Main Theorem applies (`chicken_mainTheorem`) and each player expects $5$ (`chicken_payoff`).

```math
\begin{pmatrix} 6,6 & 2,7 \\ 7,2 & 0,0 \end{pmatrix}, \qquad \mu = \begin{pmatrix} 1/3 & 1/3 \\ 1/3 & 0 \end{pmatrix}.
```

**A zero-sum game with distinct priors** (`figure6`, `figure7Prior`). Play uses only the last two rows and columns. The row player puts $1/3$ on each diagonal pair and $1/6$ on each other pair. The column player believes the reverse. Both are Bayes rational (`figure7_isRational`) and each expects $3$ (`figure7_payoff`). Neither player's law is a correlated equilibrium distribution (`figure7_not_isCEDistribution`). The row player's payoffs are

```math
\begin{pmatrix} 1 & 2 & 2 \\ -2 & 9 & -9 \\ -2 & -9 & 9 \end{pmatrix}.
```

**A 4 × 4 zero-sum game** (`footnote14Game`). The row player's payoffs $M$ and a law $\mu$ on action pairs (`footnote14Law`) are

```math
M = \begin{pmatrix} 0 & 0 & -1 & 2 \\ 0 & 0 & 2 & -1 \\ 1 & -2 & 0 & 0 \\ -2 & 1 & 0 & 0 \end{pmatrix}, \qquad
\mu = \begin{pmatrix} 1/3 & 1/6 & 0 & 0 \\ 1/6 & 1/3 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \end{pmatrix}.
```

- $\mu$ is a correlated equilibrium distribution (`footnote14_isCEDistribution`).
- Every pair $(x, y)$ of optimal strategies satisfies $x_1 y_1 + x_2 y_2 \le 5/9$ (`footnote14_agreement_le`).
- $\mu$ is not a convex combination of products $x_t \otimes y_t$ of optimal strategies (`footnote14_counterexample`), since $\mu_{11} + \mu_{22} = 2/3$.

**A general statement on zero-sum games** (`footnote14_corrected`). Let $v$ be the value of a finite zero-sum game with row payoffs $M$. The Lean statement uses costs $-M$. For every correlated equilibrium distribution $(p_{jk})$,

```math
\sum_k M_{qk}\, p_{jk} \le v \sum_k p_{jk} \quad (\text{all } j, q), \qquad \sum_j M_{jr}\, p_{jk} \ge v \sum_j p_{jk} \quad (\text{all } k, r).
```

So, given any suggestion of positive probability, the law of the opponent's action is an optimal strategy of the opponent.

## 4. Points Raised by the Blind Session

- It found no wrong sign or index, no false numerical claim and no vacuous main theorem. It checked the concrete games by hand.
- Rationality is not required on cells of probability zero, so the theorems that assume it are slightly stronger.
- Common knowledge is not taken modulo states of probability zero. Such a state can link cells and enlarge $M(\omega)$.
- The common knowledge theorem concerns the conditional law on $M(\omega)$, not the law under $p$.
- Only finitely supported laws and mixtures are covered.
- The general zero-sum statement is one direction only, and it assumes that an optimal pair is given.

## 5. Comparison with the Paper

- The definitions, Proposition 2.3, the Main Theorem, the converse and the remarks of Sections 4(d), 4(g), 4(h) and 5 match the paper. The treatment of cells of probability zero is added.
- The $4 \times 4$ game contradicts footnote 14. The general zero-sum statement is the proposed replacement.
- Every result depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 6. Second Blind Reading

A second AI session read the file without comments and with neutral names (for example `gameD` instead of `footnote14Game`), so nothing pointed to the source. Its definitions and statements agree with Sections 1 to 3. It recomputed every payoff and inequality of the three concrete games by hand, including the bound $5/9$ against $2/3$. It found no error. It added these remarks:

- The general statement on zero-sum games assumes an optimal pair. It is not specific to the 4 × 4 game, and it gives one direction only.
- The equivalence with explicit information is about distributions, not about a fixed law, partitions and map.
- The result on distinct priors rules out only the two laws given by the two priors of the example.
