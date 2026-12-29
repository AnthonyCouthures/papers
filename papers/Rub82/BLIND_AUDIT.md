# Blind LaTeX Audit

Sections 1 to 5 were written from the compiled code alone, with comments and proofs removed, by an agent that did not open the paper. They report what the code says. Section 6 was added afterwards by the formalizing agent, which had read the paper. No human has checked this audit against the paper.

## 1. Model

**Partitions.** A partition of the pie is a number $s \in S = [0,1]$. It is always the share of player 1 (`row`), whoever proposes it. Player 2 (`col`) gets $1-s$. (`S`, `part`)

**Shares.** Write $s_1 = s$ and $s_2 = 1-s$. (`share`)

**Outcomes.** An outcome is either an agreement $(s,t)$ with $s \in S$ and $t \in \lbrace 0,1,2,\dots \rbrace$, or perpetual disagreement $D$. Play only produces dates $t \ge 1$. Date $0$ is used as a reference date meaning "now". (`Outcome`, `one_le_of_outcome_eq`)

**Delay.** The delay map sends $(s,t)$ to $(s,t+1)$ and $D$ to $D$. (`Outcome.delay`)

**Preferences.** Player $i$ has a binary relation $\succsim_i$ on outcomes. Strict preference $a \succ_i b$ means $a \succsim_i b$ and not $b \succsim_i a$. Indifference $a \sim_i b$ means both directions hold. (`Pref`, `Better`, `Indiff`)

**Strategies.** A pure strategy $f$ has two parts. Both depend on the finite list $h$ of past offers, all of which were rejected. (`Strategy`)

- A proposal $f^{P}(h) \in S$, used when the player must propose after $h$.
- An answer $f^{A}(h,s) \in \lbrace \text{yes}, \text{no} \rbrace$, used when the player faces the offer $s$ after $h$.

A strategy is defined at every list, including lists where the player does not have that role. Those values never matter.

**Residual strategies.** For a list $h$, the residual strategy $f|h$ is $(f|h)(h') = f(h h')$, where $h h'$ is $h$ followed by $h'$. (`Strategy.after`)

**Play.** Let $p$ be the strategy of the player who proposes first and $q$ the strategy of the other player. Rounds are $n = 0,1,2,\dots$. The strategy $p$ proposes in even rounds and $q$ proposes in odd rounds. The history before round $n$ is the list of the first $n$ offers. The player who does not propose answers. (`mover`, `history`, `offer`, `Accepted`)

**Outcome of play.** Let $n$ be the first round whose offer $s$ is accepted. Then

```math
\mathrm{Out}(p,q) = (s,\ n+1), \qquad \mathrm{Out}(p,q) = D \ \text{ if no offer is ever accepted.}
```

So agreement on the very first offer has date $1$. The first argument of $\mathrm{Out}$ is always the first proposer. (`outcome`)

**Perfect equilibrium.** Let player $i$ propose first with strategy $p$, and let $j \ne i$ use $q$. The pair $(p,q)$ is a perfect equilibrium when six conditions hold for every list $h$ and every offer $s$. (`IsPerfect`)

When $|h|$ is even, player $i$ proposes and player $j$ answers:

1. No strategy $p'$ gives $\mathrm{Out}(p', q|h) \succ_i \mathrm{Out}(p|h, q|h)$. (`propose_first`)
2. If $q$ accepts $s$ after $h$, no strategy $q'$ gives $\mathrm{Out}(q', p|hs) \succ_j (s,0)$. (`accept_second`)
3. If $q$ rejects $s$ after $h$, then $\mathrm{Out}(q|hs, p|hs) \succsim_j (s,0)$. (`reject_second`)

When $|h|$ is odd, player $j$ proposes and player $i$ answers:

4. No strategy $q'$ gives $\mathrm{Out}(q', p|h) \succ_j \mathrm{Out}(q|h, p|h)$. (`propose_second`)
5. If $p$ accepts $s$ after $h$, no strategy $p'$ gives $\mathrm{Out}(p', q|hs) \succ_i (s,0)$. (`accept_first`)
6. If $p$ rejects $s$ after $h$, then $\mathrm{Out}(p|hs, q|hs) \succsim_i (s,0)$. (`reject_first`)

**The clock restarts at every history.** The date in these conditions is counted from the current subgame, not from the start of the game. For a responder, "accept now" has date $0$ and the next offer has date $1$. For a proposer, the current offer has date $1$. Time-stationary evaluation is therefore part of the definition of equilibrium.

**Equilibrium partitions.** $\mathrm{PEP}_i$ is the set of $s \in S$ such that some perfect equilibrium with player $i$ proposing first ends with agreement on $s$, at any date. For both values of $i$, $s$ is the share of player 1. (`PEP`)

**The set Delta.** The set $\Delta$ contains the pairs $(x,y) \in S \times S$ such that

```math
y = \min \lbrace y' : (y',0) \succsim_1 (x,1) \rbrace, \qquad
x = \max \lbrace x' : (x',0) \succsim_2 (y,1) \rbrace .
```

Both extrema must be attained. So $y$ is the least share player 1 accepts now rather than get $x$ tomorrow. And $x$ is the most player 2 concedes now rather than get $y$ tomorrow. (`Delta`)

**Projections.** $\Delta_1$ is the set of first coordinates of $\Delta$, and $\Delta_2$ the set of second coordinates. (`Delta₁`, `Delta₂`)

**Associated strategic game.** For each first proposer $i$, there is a normal-form game where player 1 picks $f$ and player 2 picks $g$. The payoff of each player is the outcome of play itself, ranked by that player's own preference. It is a game with ordinal payoffs, not numbers. With total preferences, $(f,g)$ is a Nash equilibrium exactly when neither player has a deviation with a strictly better outcome. (`Ranked`, `play`, `bargainingGame`, `isNash_iff`)

**Whose turn.** After a list $h$ in the game that player 1 opens, player 1 proposes if $|h|$ is even and player 2 if $|h|$ is odd. (`turn`)

**Stationary strategies.** The strategy of player $i$ with parameters $(x,y)$ always proposes $x$, and accepts $s$ exactly when $s_i \ge y_i$. (`stationary`)

## 2. Assumptions on preferences

**Printed package.** Player $i$'s relation satisfies all of the following. (`PrintedAxioms`)

- It is total and transitive.
- Pie is desirable: if $r_i > s_i$ then $(r,t) \succ_i (s,t)$ for all $t$. (`pie`)
- Time is valuable: if $s_i > 0$ and $t_1 < t_2$ then $(s,t_1) \succ_i (s,t_2)$. (`time`)
- If $s_i > 0$ then $(s,t) \succ_i D$. (`disagree`)
- One-period stationarity: $(r,t_1) \succsim_i (s,t_1+1)$ if and only if $(r,t_2) \succsim_i (s,t_2+1)$. It covers only comparisons one period apart. (`stationary`)
- Upper closedness: if $r^n \to r$ and $(r^n,t_1) \succsim_i (s,t_2)$ for all $n$, then $(r,t_1) \succsim_i (s,t_2)$. The same holds with $D$ in place of $(s,t_2)$. (`upper`, `upper_disagree`)
- Increasing compensation: if $(r,1) \sim_i (s,0)$, $(r',1) \sim_i (s',0)$ and $s_i < s'_i$, then $r_i - s_i \le r'_i - s'_i$. It says nothing when no such indifferences exist. (`compensation`)

**Full package.** This is the printed package plus lower closedness: if $r^n \to r$ and $(s,t_2) \succsim_i (r^n,t_1)$ for all $n$, then $(s,t_2) \succsim_i (r,t_1)$. (`Axioms`)

**Basic time preference.** The relation is total and transitive, and pie is strictly desirable. Time is only weakly valuable: $t_1 \le t_2$ gives $(s,t_1) \succsim_i (s,t_2)$. Also $(s,t) \succsim_i D$ always, and strictly if $s_i > 0$. There is no continuity, stationarity or compensation. (`TimePref`)

**Weak package.** This is basic time preference plus upper closedness, lower closedness (both between agreements only) and increasing compensation. It has no stationarity condition and no strict impatience. (`WeakAxioms`)

**Impatience.** If $s_i > 0$ then $(s,0) \succ_i (s,1)$. (`Impatient`)

**Shift invariance.** If $a \succsim_i b$ then the delayed outcomes satisfy $a^{+1} \succsim_i b^{+1}$, for all outcomes including $D$. This is one implication, for every time gap. No package above lists it. (`ShiftInvariant`)

**Relations between packages.** Printed implies basic time preference and impatience. Full implies weak. So full implies weak plus impatience. (`PrintedAxioms.timePref`, `PrintedAxioms.impatient`, `Axioms.weak`)

**Fixed bargaining cost.** The parameter is a real number $c$. The relation is total and transitive. Agreements are ranked by $s_i - c t$. Every agreement is weakly better than $D$, and strictly if $s_i > 0$. The definition puts no sign on $c$. (`IsFixedCost`)

- For $c \ge 0$ it satisfies the weak package and shift invariance. For $c > 0$ it satisfies the full package and impatience.
- For every real $c$ an example exists: utility $s_i - ct$ with $D$ at minus infinity. (`costPref`, `costPref_isFixedCost`)

**Fixed discount factor.** The parameter is a real number $\delta$. The relation is total and transitive, and $D$ is ranked as for fixed costs. (`IsDiscounting`)

- If $\delta \ne 0$, agreements are ranked by $s_i \delta^t$.
- If $\delta = 0$, the ranking is lexicographic: an earlier date always wins, and at equal dates the larger share wins.
- For $0 \le \delta \le 1$ it satisfies the weak package and shift invariance. For $0 \le \delta < 1$ it satisfies the full package. Impatience is stated for $\delta < 1$.
- For $\delta > 0$ an example is utility $s_i \delta^t$ with $D$ worth $0$. For $\delta = 0$ an example is the fixed cost $c = 2$. (`discountPref_isDiscounting`, `costPref_two_isDiscounting_zero`)

## 3. Main statements

In Lemmas 1 to 4, Propositions 2 to 4 and the main theorem, both players satisfy the full package.

- **Lemma 1.** If $a \in \mathrm{PEP}_1$ and $b > a$, some $c \in \mathrm{PEP}_2$ satisfies $(c,1) \succsim_2 (b,0)$. (`lemma1`)
- **Lemma 2.** If $a \in \mathrm{PEP}_2$ and $b < a$, some $c \in \mathrm{PEP}_1$ satisfies $(c,1) \succsim_1 (b,0)$. (`lemma2`)
- **Lemma 3.** If $a \in \mathrm{PEP}_1$ and $(b,1) \succ_2 (a,0)$, some $c \in \mathrm{PEP}_1$ satisfies $(c,1) \succsim_1 (b,0)$. (`lemma3`)
- **Lemma 4.** If $a \in \mathrm{PEP}_2$ and $(b,1) \succ_1 (a,0)$, some $c \in \mathrm{PEP}_2$ satisfies $(c,1) \succsim_2 (b,0)$. (`lemma4`)
- **Immediate agreement.** Assume $\mathrm{PEP}_1 \cap \mathrm{PEP}_2 = \emptyset$. If a perfect equilibrium ends in agreement at date $t$, then $t = 1$. No assumption on preferences is made. The case $D$ is not addressed. (`immediate_agreement`)
- **Proposition 1.** Under the printed package for both players, $(x,y) \in \Delta$ implies $x \in \mathrm{PEP}_1$ and $y \in \mathrm{PEP}_2$. (`proposition1`)
- **Proposition 2.** $\Delta$ is not empty. (`proposition2`)
- **Proposition 3.** There are $x_1 \le x_2$ in $S$ and a real $\varepsilon$ with $0 \le \varepsilon \le x_1$ such that $(x,y) \in \Delta$ if and only if $x_1 \le x \le x_2$ and $y = x - \varepsilon$. So $\Delta$ is a closed segment parallel to the diagonal, possibly one point. (`proposition3`)
- **Proposition 4.** $\mathrm{PEP}_1 \subseteq \Delta_1$ and $\mathrm{PEP}_2 \subseteq \Delta_2$. (`proposition4`)
- **Nash equilibria.** Under the printed package for both players, for every $s \in S$ the game opened by player 1 has a Nash equilibrium with outcome $(s,1)$. (`nash_proposition`)
- **Perfect implies Nash in every subgame.** Assume both players have basic time preferences and shift invariance. Let $(f,g)$ be a perfect equilibrium with player 1 first. Then for every list $h$, $(f|h, g|h)$ is a Nash equilibrium of the strategic game opened by the player whose turn it is after $h$. Dates again restart at $h$. (`IsPerfect.nash_subgame`)

**Conclusion package.** The main theorems prove five facts together. (`Conclusion`)

1. $\mathrm{PEP}_1 = \Delta_1$. (`first_eq`)
2. $\mathrm{PEP}_2 = \Delta_2$. (`second_eq`)
3. $\mathrm{PEP}_1 = [x_1,x_2]$ for some $x_1 \le x_2$ in $S$, so it is not empty. (`first_interval`)
4. $\mathrm{PEP}_2 = [y_1,y_2]$ for some $y_1 \le y_2$ in $S$, so it is not empty. (`second_interval`)
5. For some real $\varepsilon \ge 0$, $\mathrm{PEP}_2 = \mathrm{PEP}_1 - \varepsilon$ as sets of reals. (`shift`)

**Main theorem.** If both players satisfy the full package, the five facts hold. (`main_theorem`)

**Main theorem, weak form.** If both players satisfy the weak package and at least one player is impatient, the five facts hold. (`main_theorem_weak`)

**Fixed costs.** Player 1 has cost $c_1$ and player 2 has cost $c_2$.

- If $c_1 > c_2 \ge 0$, then $\mathrm{PEP}_1 = \lbrace \min(c_2,1) \rbrace$. (`conclusion1_gt`)
- If $c_1 = c_2 = c \ge 0$, then $\mathrm{PEP}_1 = [\min(c,1),\ 1]$. For $c = 0$ this is all of $S$. (`conclusion1_eq`)
- If $0 \le c_1 < c_2$, then $\mathrm{PEP}_1 = \lbrace 1 \rbrace$. (`conclusion1_lt`)
- If $c_1, c_2 \ge 0$ and one is positive, the five facts hold. (`conclusion_fixedCost`)

**Fixed discount factors.** Let $0 \le \delta_1, \delta_2 \le 1$ with $\delta_1 < 1$ or $\delta_2 < 1$. Then $\mathrm{PEP}_1$ is a single point. (`conclusion2`)

```math
\mathrm{PEP}_1 = \left\lbrace \frac{1-\delta_2}{1-\delta_1\delta_2} \right\rbrace
```

**Delayed agreement.** Let both players have the same fixed cost $c > 0$. Take any function $\varepsilon : S \to S$ with $\varepsilon(x) \le \max(0, x-c)$ for all $x$. Suppose $x_0$ maximizes $\varepsilon$ and $\varepsilon(x_0) \ge 2c$. Then some perfect equilibrium with player 1 first has outcome $(\varepsilon(x_0), 2)$. The hypotheses force $c \le 1/3$. The function $\varepsilon$ need not be continuous. (`delayed_agreement`)

## 4. Counterexamples

**The step preference.** Define a starting value and a one-period delay map. (`stepValue`, `stepDelay`)

```math
v(s) = \begin{cases} s & s < 1/4 \\ s+1 & s \ge 1/4 \end{cases}
\qquad
d(v) = \begin{cases} v - 3/2 & v < 3/2 \\ v - 5/4 & v \ge 3/2 \end{cases}
```

The utility of $(s,t)$ is $d$ applied $t$ times to $v(s)$. The utility of $D$ is minus infinity. Both maps are strictly increasing and continuous only from the right. (`stepUtility`, `stepPref`)

This relation satisfies the printed package for player 1. The least share player 1 accepts now instead of $x$ tomorrow is $0$ if $x < 1/2$ and $1/4$ if $x \ge 1/2$. (`stepPref_printedAxioms`, `stepPref_cutoff`)

No $r, s$ satisfy $(r,1) \sim_1 (s,0)$ here, because the values $d(v(r))$ and $v(s)$ never meet. So increasing compensation holds vacuously for this relation.

**The printed package is not enough.** Give player 1 the step preference and player 2 the fixed cost $2/5$. Then $\Delta = \lbrace (2/5, 0),\ (13/20, 1/4) \rbrace$. The theorem states that some preferences satisfy the printed package for both players and have

- $\Delta_1 = \lbrace 2/5,\ 13/20 \rbrace$,
- $\Delta_1 \subseteq \mathrm{PEP}_1$,
- the five facts of the conclusion do not all hold.

The code does not say which fact fails. If $\mathrm{PEP}_1 = \Delta_1$, then $\mathrm{PEP}_1$ is two points and not an interval, so facts 1 and 3 cannot both hold. (`printed_theorem_fails`, `mem_delta_stepPrefs`)

**Large costs need truncation.** Some preferences have fixed costs $c_1 = 3$ and $c_2 = 2$, with $\mathrm{PEP}_1 = \lbrace 1 \rbrace$ and no element of $\mathrm{PEP}_1$ equal to $2$. The last part is immediate because shares are at most $1$. The point is that the answer is $\min(c_2,1)$, not $c_2$. (`printed_conclusion1_fails`)

**Discount factor one.** A player with $\delta = 1$ never satisfies the printed package. (`discount_one_violates_time`)

## 5. Concrete instances

- **Equal discount factors.** Both factors are $1/2$. With utilities $s_i (1/2)^t$ and $D$ worth $0$, the five facts hold and $\mathrm{PEP}_1 = \lbrace 2/3 \rbrace$. An unnamed example also checks $(2/3, 1/3) \in \Delta$. (`main_theorem_half`)
- **Unequal costs.** With $c_1 = 1/10$ and $c_2 = 1/5$, the five facts hold and $\mathrm{PEP}_1 = \lbrace 1 \rbrace$. (`main_theorem_costs`)
- **The equal split is not perfect.** With the same costs, suppose both players always propose $1/2$ and accept exactly when their own share is at least $1/2$. This pair is not a perfect equilibrium when player 1 proposes first. (`half_not_perfect`)
- **Delay.** When both players have cost $1/10$, some perfect equilibrium with player 1 first reaches agreement at date $2$. The agreed partition is not specified in the statement. (`delayed_agreement_tenth`)

## 6. Comparison with the paper (not blind)

- **Model and equilibrium.** The model, perfect equilibrium, and $\Delta$ agree with Sections 2, 3 and 5 of the paper. The six conditions match (P-1) to (P-6), including the parity of the history and the date $0$ for the current offer. The paper writes $A$ for $\mathrm{PEP}_1$ and $B$ for $\mathrm{PEP}_2$.
- **Assumptions.** The printed package matches (A-1) to (A-5). The full package adds the second direction of continuity, which the paper's proofs use but its text omits.
- **Lemmas 1 to 4, Propositions 1 to 4, Theorem.** The statements agree. The paper claims Lemmas 1 to 4 from (A-1) and (A-2) alone. The code also uses continuity.
- **Conclusion 1.** The paper has $c_2$ where the code has $\min(c_2,1)$, and $c$ where the code has $\min(c,1)$. The two agree when costs are at most $1$.
- **Conclusion 2.** The formula agrees. The paper also asks for one strictly positive factor, which the code does not need.
- **Delayed agreement.** The code follows the definition of $\varepsilon$ on p. 107. The inequality in the discussion on p. 108 has the opposite sign and is a misprint.

## 7. Second blind reading

A second AI session read the file without comments and with neutral names, so nothing pointed to the source. Its definitions and statements agree with sections 1 to 5. It checked the timing and parity of all six equilibrium conditions, solved the equations of both families again, and rebuilt the counterexample by hand. It found no error. It added these remarks:

- The step from perfect equilibrium to Nash equilibrium in every subgame assumes that comparisons survive a common delay of any length. This does not follow from (A-1) to (A-5) as printed, but both families satisfy it.
- The counterexample shows that two parts of the printed Theorem cannot both hold. It does not say which one fails.
- The hypotheses of the example of delayed agreement force $c\le 1/3$.
- Only pure strategies are considered, as in the paper.
