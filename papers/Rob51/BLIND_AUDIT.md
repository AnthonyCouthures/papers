# Blind LaTeX audit (Rob51)

A separate AI session translated the Lean code back into mathematics. It received the code without comments and was told
not to open the paper. File and directory names still hinted at the source, and it ran the same model that wrote the
formalization. The text below edits its report for length. The comparison in section 4 was then made by the formalizing
session, which had the paper. No human has checked either part against the paper.

## 1. Definitions

Throughout, $A = (a_{ij})$ is a real matrix with finitely many rows $i$ and columns $j$.

- **Update rule** (`Rule`): the row player always reads $V(t)$. The column player reads $U(\rho(t))$, where $\rho(t) = t$ for the simultaneous rule and $\rho(t) = t+1$ for the alternating rule.
- **Step** (`IsStep`): at time $t$, there are a row $i$ and a column $j$ with

```math
v_i(t) = \max V(t), \quad u_j(\rho(t)) = \min U(\rho(t)), \quad U(t+1) = U(t) + A_{i\cdot}, \quad V(t+1) = V(t) + A_{\cdot j}.
```

  Ties may be broken in any way.
- **Vector system** (`IsVectorSystem`): $\min U(0) = \max V(0)$, and there is a step at every time $t \ge 0$.
- **Matrix game** (`matrixGame`): one player picks $j$ and pays $a_{ij}$, the other picks $i$ and receives it.
- **Value** (`value`): $v(A) = \sup_x \inf_y \sum_{i,j} a_{ij} x_i y_j$ over mixed strategies $x$ of the row player and $y$ of the column player.
- **Solution** (`IsSolution`): mixed strategies $(x, y)$ with $\min_j \sum_i a_{ij} x_i = \max_i \sum_j a_{ij} y_j$.
- **Gap** (`gap`): $g(t) = \max V(t) - \min U(t)$.
- **Eligible row or column** (`RowEligible`, `ColEligible`): row $i$ is eligible in $[t, t']$ if $v_i(t_1) = \max V(t_1)$ for some $t_1$ in this closed interval. Column $j$ is eligible if $u_j(t_2) = \min U(t_2)$ for some $t_2$ in it.

## 2. Statements

The statements about vector systems hold for both update rules. The one about fictitious play concerns simultaneous choices.

- **Existence and value of solutions** (`exists_isSolution`, `IsSolution.min_eq_value`, `IsSolution.max_eq_value`): if there is at least one row and one column, a solution exists. At every solution, both sides of the defining equation equal $v(A)$.
- **Lemma 1** (`lemma1`): for a vector system, $\liminf_{t \to \infty} g(t)/t \ge 0$.
- **Lemma 2** (`lemma2_U`, `lemma2_V`): let $|a_{ij}| \le a$. If all columns are eligible in $[s, s+t]$, then $\max U(s+t) - \min U(s+t) \le 2at$. If all rows are eligible there, the same bound holds for $V$.
- **Lemma 3** (`lemma3`): if $|a_{ij}| \le a$, $\min U(0) = \max V(0)$ and all rows and columns are eligible in $[s, s+t]$, then $g(s+t) \le 4at$.
- **Inequality (3)** (`inequality_three_row`, `inequality_three_col`): let $T > 0$. Suppose every path of the matrix without row (or column) $k$ that starts with gap zero has gap less than $\delta$ after $T$ steps. If $k$ is not eligible in $[s, s+T]$, then $g(s+T) < g(s) + \delta$.
- **Lemma 4** (`lemma4`): for every $A$ and $\varepsilon > 0$ there is a $t_0$ such that every vector system of $A$ satisfies $g(t) < \varepsilon t$ for all $t \ge t_0$. The same $t_0$ serves all systems.
- **Main theorem** (`main_theorem`): for every vector system,

```math
\lim_{t \to \infty} \frac{\min U(t)}{t} = \lim_{t \to \infty} \frac{\max V(t)}{t} = v(A).
```

- **Main theorem without the starting condition** (`main_theorem_of_step`): the same limits hold for arbitrary $U(0)$ and $V(0)$.
- **Bounds from zero vectors** (`zero_start_bounds`): if $U(0) = 0$ and $V(0) = 0$, then $\min U(t)/t \le v(A) \le \max V(t')/t'$ for all $t, t' > 0$.
- **Equal bounds give a solution** (`zero_start_solution`): if these two bounds agree for some $t, t' > 0$, there is a solution $(x, y)$ with $U(t) = t \sum_i x_i A_{i\cdot}$ and $V(t') = t' \sum_j y_j A_{\cdot j}$.
- **Vector systems exist** (`exists_isVectorSystem`): every pair of starting vectors with $\min U(0) = \max V(0)$ extends to a vector system.
- **Fictitious play** (`hasFictitiousPlayProperty`): let both players repeatedly best-respond to the empirical frequencies of the other's past choices, after an arbitrary first round. For every $\varepsilon > 0$, the frequencies are an $\varepsilon$-equilibrium of the zero-sum game for all large $t$.
- **A false variant** (`last_display_min_V_false`): for the matrix with rows $(1)$ and $(0)$, there is a vector system in which $\min V(t)/t$ does not converge to $v(A)$. The quotient is $0$ and the value is $1$.

## 3. Non-vacuity and soundness checks

The example is matching pennies, with value $0$ (`value_pennies`):

```math
A = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}.
```

**Simultaneous rule** (`isVectorSystem_pennies`). The path has period 8. The auditor checked one full period by hand:

```math
\begin{array}{c|cc|cc}
t & U(t) & V(t) & \text{row added} & \text{column added} \\ \hline
0 & (2,2) & (2,-2) & 1 & 2 \text{ (tie)} \\
1 & (3,1) & (1,-1) & 1 & 2 \\
2 & (4,0) & (0,0) & 2 \text{ (tie)} & 2 \\
3 & (3,1) & (-1,1) & 2 & 2 \\
4 & (2,2) & (-2,2) & 2 & 1 \text{ (tie)} \\
5 & (1,3) & (-1,1) & 2 & 1 \\
6 & (0,4) & (0,0) & 1 \text{ (tie)} & 1 \\
7 & (1,3) & (1,-1) & 1 & 1
\end{array}
```

**Alternating rule** (`isVectorSystem_penniesAlt`). The path has period 2. It alternates between $U = V = (0, 0)$ and $U = (1, -1)$, $V = (-1, 1)$.

The main theorem is applied to both paths (`main_theorem_pennies`, `main_theorem_pennies_alternating`).

The auditor found no contradictory hypotheses and no definition that makes the theorem trivial. It noted these limits:

- The two paths are bounded, so their averages tend to $0$ even without the theorem. They show that the hypotheses can hold together, not that the theorem is strong. The $2 \times 1$ game above has a nonzero value and also satisfies the hypotheses.
- `zero_start_solution` has no finiteness hypothesis. With infinitely many rows or columns, Lean's convention for unbounded suprema can make it meaningless. For matrices, all maxima and minima are attained.
- The value is defined as a maximin. That it equals the minimax comes from the solution lemmas.
- The fictitious play statement says that frequencies are eventually approximate equilibria. It does not say that they converge to a point.
- No rate of convergence is stated.

Every theorem depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 4. Comparison with the paper

- Definitions 1 and 2, the alternate rule, Lemmas 1–4 and the Theorem match the paper. Lemmas 2 and 3 allow any bound $a$ on the entries, not only the largest absolute value.
- The last display on p. 301 prints $\min V(t)$ where the Theorem has $\min U(t)$. The false variant above shows that the difference matters.
- The version without the starting condition and the fictitious play statement are not in the paper.

## 5. Second blind reading

A second AI session read the file without comments and with neutral names, so nothing pointed to the source. Its definitions and statements agree with sections 1 and 2. It checked every step of the example paths by hand, and the path of period 8 also with a script. It found no error. It added these remarks:

- The path of period 8 satisfies both update rules, so it does not separate them. The path of period 2 satisfies only the alternating rule.
- Lemma 1 is weaker than what the file proves, since the average gap tends to $0$.
