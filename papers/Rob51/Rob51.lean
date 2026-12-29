module

public import GameTheoryLib.NormalForm.ZeroSum.Minimax
public import GameTheoryLib.Repeated.Learning.FictitiousPlay
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Order.LiminfLimsup

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer
import Mathlib.Tactic

/-!
# Robinson's iterative method for zero-sum games

Two players repeatedly play a finite zero-sum game with payoff matrix `A`. The first player
chooses a row `i` and receives `A i j` from the second player, who chooses a column `j`. At each
step the row player plays a best reply to the accumulated columns and the column player plays a
best reply to the accumulated rows. Whatever the starting vectors and the way ties are broken,
the averages of both players' guarantees converge to the value of the game.

The payoff matrix is mapped to a cost-form `GameTheoryLib.ZeroSumGame`: the column player is the
minimizer and the row player the maximizer. Mixed strategies, the value and the minimax theorem
come from the library. The accumulated vectors `U` and `V` are specific to the paper.

Maxima and minima of finite vectors are written `⨆ i, v i` and `⨅ j, u j`. They are attained
because the index types are finite and nonempty.

Reference: Robinson, *An Iterative Method of Solving a Game*, Annals of Mathematics 54(2)
(1951), 296–301.
-/

namespace Rob51

@[expose] public section

universe u v

open Convexity Filter GameTheoryLib GameTheoryLib.MathlibExtras Topology

variable {I J : Type*}

/-! ### The model -/

/-- The two variants of the method. They differ in which row vector the column player reads.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), p. 297. -/
inductive Rule where
  /-- Both players read the vectors of time `t`. -/
  | simultaneous
  /-- The column player reads the row vector of time `t + 1`. -/
  | alternating

/-- The time of the vector `U` that the column player reads at step `t`: `U t` under the
simultaneous rule, and the already updated `U (t + 1)` under the alternating rule. -/
def Rule.readTime : Rule → ℕ → ℕ
  | .simultaneous, t => t
  | .alternating, t => t + 1

/-- Step `t` of the method. A row `i` attaining `max V(t)` is added to `U`, and a column `j`
attaining the minimum of the vector `U` read by the column player is added to `V`. Ties may be
broken in any way.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), Definition 1. -/
def IsStep (r : Rule) (A : Matrix I J ℝ) (U : ℕ → J → ℝ) (V : ℕ → I → ℝ) (t : ℕ) : Prop :=
  ∃ i j, V t i = ⨆ i', V t i' ∧
    U (r.readTime t) j = ⨅ j', U (r.readTime t) j' ∧
    U (t + 1) = U t + A.row i ∧ V (t + 1) = V t + A.col j

/-- A vector system for `A`: two sequences of vectors that start with `min U(0) = max V(0)` and
follow the method at every step. `Rule.simultaneous` is Definition 1 and `Rule.alternating` is
the alternate notion.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), Definition 1. -/
structure IsVectorSystem (r : Rule) (A : Matrix I J ℝ) (U : ℕ → J → ℝ) (V : ℕ → I → ℝ) :
    Prop where
  /-- The starting vectors satisfy `min U(0) = max V(0)`. -/
  init : ⨅ j, U 0 j = ⨆ i, V 0 i
  /-- Every step follows the method. -/
  step : ∀ t, IsStep r A U V t

/-- The zero-sum game of a payoff matrix, in the library's cost form. The second player chooses
a column `j` and pays `A i j`; the first player chooses a row `i` and receives it. -/
def matrixGame (A : Matrix I J ℝ) : ZeroSumGame J I ℝ where
  cost j i := A i j

/-- The value `v` of the game: the most that the row player can guarantee with a mixed strategy.
`IsSolution.min_eq_value` and `IsSolution.max_eq_value` identify it with the paper's `v`. -/
noncomputable def value (A : Matrix I J ℝ) : ℝ :=
  ⨆ x : MixedStrategy I, ⨅ y : MixedStrategy J, (matrixGame A).expectedCost y x

/-- A solution `(x, y)` of the game: equality holds in inequality (1), that is
`min_j ∑ i, x i * A i j = max_i ∑ j, A i j * y j`.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), p. 296. -/
def IsSolution (A : Matrix I J ℝ) (x : MixedStrategy I) (y : MixedStrategy J) : Prop :=
  ⨅ j, x.iConvexComb (fun i => A i j) = ⨆ i, y.iConvexComb (fun j => A i j)

/-- The gap `max V(t) - min U(t)` that the proof has to control. -/
noncomputable def gap (U : ℕ → J → ℝ) (V : ℕ → I → ℝ) (t : ℕ) : ℝ :=
  (⨆ i, V t i) - ⨅ j, U t j

/-- Row `i` is eligible in the interval `(t, t')` if it attains `max V` at some time of the closed
interval.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), Definition 2. -/
def RowEligible (V : ℕ → I → ℝ) (t t' : ℕ) (i : I) : Prop :=
  ∃ t₁, t ≤ t₁ ∧ t₁ ≤ t' ∧ V t₁ i = ⨆ i', V t₁ i'

/-- Column `j` is eligible in the interval `(t, t')` if it attains `min U` at some time of the
closed interval.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), Definition 2. -/
def ColEligible (U : ℕ → J → ℝ) (t t' : ℕ) (j : J) : Prop :=
  ∃ t₂, t ≤ t₂ ∧ t₂ ≤ t' ∧ U t₂ j = ⨅ j', U t₂ j'

/-! ### A concrete example -/

/-- Matching pennies: the row player wins `1` if the two signs agree and loses `1` otherwise. -/
def pennies : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]

/-- First coordinate of `U(t) - 2` along a path of period 8. -/
def cycleU (t : ℕ) : ℝ := ![0, 1, 2, 1, 0, -1, -2, -1] (Fin.ofNat 8 t)

/-- First coordinate of `V(t)` along a path of period 8. -/
def cycleV (t : ℕ) : ℝ := ![2, 1, 0, -1, -2, -1, 0, 1] (Fin.ofNat 8 t)

/-- Accumulated rows of a simultaneous vector system for matching pennies. -/
def penniesU (t : ℕ) : Fin 2 → ℝ := ![2 + cycleU t, 2 - cycleU t]

/-- Accumulated columns of a simultaneous vector system for matching pennies. -/
def penniesV (t : ℕ) : Fin 2 → ℝ := ![cycleV t, -cycleV t]

/-- The supremum of a vector with two entries is their maximum. -/
theorem iSup_fin_two (v : Fin 2 → ℝ) : ⨆ i, v i = max (v 0) (v 1) := by
  refine le_antisymm (ciSup_le fun i => ?_) (max_le ?_ ?_)
  · fin_cases i <;> simp
  · exact le_ciSup (Set.finite_range v).bddAbove 0
  · exact le_ciSup (Set.finite_range v).bddAbove 1

/-- The infimum of a vector with two entries is their minimum. -/
theorem iInf_fin_two (v : Fin 2 → ℝ) : ⨅ i, v i = min (v 0) (v 1) := by
  refine le_antisymm (le_min ?_ ?_) (le_ciInf fun i => ?_)
  · exact ciInf_le (Set.finite_range v).bddBelow 0
  · exact ciInf_le (Set.finite_range v).bddBelow 1
  · fin_cases i <;> simp

/-- An explicit vector system of period 8, starting from `U(0) = (2, 2)` and `V(0) = (2, -2)`. -/
theorem isVectorSystem_pennies :
    IsVectorSystem .simultaneous pennies penniesU penniesV where
  init := by
    rw [iSup_fin_two, iInf_fin_two]
    norm_num [penniesU, penniesV, cycleU, cycleV]
  step t := by
    have hmod : Fin.ofNat 8 (t + 1) = Fin.ofNat 8 t + 1 := by
      ext; simp [Fin.val_add]
    unfold IsStep
    simp only [iSup_fin_two, iInf_fin_two, Rule.readTime, penniesU, penniesV, cycleU, cycleV,
      hmod]
    generalize Fin.ofNat 8 t = k
    refine ⟨![0, 0, 1, 1, 1, 1, 0, 0] k, ![1, 1, 1, 1, 0, 0, 0, 0] k, ?_, ?_, ?_, ?_⟩
    · fin_cases k <;> norm_num
    · fin_cases k <;> norm_num
    · ext j; fin_cases k <;> fin_cases j <;> norm_num [pennies, Matrix.row]
    · ext j; fin_cases k <;> fin_cases j <;> norm_num [pennies, Matrix.col]

/-- Accumulated rows of an alternating vector system for matching pennies. -/
def penniesAltU (t : ℕ) : Fin 2 → ℝ := if Even t then ![0, 0] else ![1, -1]

/-- Accumulated columns of an alternating vector system for matching pennies. -/
def penniesAltV (t : ℕ) : Fin 2 → ℝ := if Even t then ![0, 0] else ![-1, 1]

/-- An explicit alternating vector system of period 2, starting from zero. -/
theorem isVectorSystem_penniesAlt :
    IsVectorSystem .alternating pennies penniesAltU penniesAltV where
  init := by simp [iSup_fin_two, iInf_fin_two, penniesAltU, penniesAltV]
  step t := by
    rcases Nat.even_or_odd t with h | h
    · have h' : ¬ Even (t + 1) := Nat.not_even_iff_odd.mpr h.add_one
      refine ⟨0, 1, ?_, ?_, ?_, ?_⟩
      · simp [iSup_fin_two, penniesAltV, h]
      · have hU : penniesAltU (t + 1) = ![1, -1] := by
          unfold penniesAltU
          split
          · contradiction
          · rfl
        simp [iInf_fin_two, Rule.readTime, hU]
      · ext j; fin_cases j <;> simp [penniesAltU, pennies, Matrix.row, h, h']
      · ext i; fin_cases i <;> simp [penniesAltV, pennies, Matrix.col, h, h']
    · have h' : Even (t + 1) := h.add_one
      have h : ¬ Even t := Nat.not_even_iff_odd.mpr h
      refine ⟨1, 0, ?_, ?_, ?_, ?_⟩
      · simp [iSup_fin_two, penniesAltV, h]
      · simp [iInf_fin_two, penniesAltU, Rule.readTime, h']
      · ext j; fin_cases j <;> simp [penniesAltU, pennies, Matrix.row, h, h']
      · ext i; fin_cases i <;> simp [penniesAltV, pennies, Matrix.col, h, h']

example : IsVectorSystem .simultaneous pennies penniesU penniesV := isVectorSystem_pennies

example : IsVectorSystem .alternating pennies penniesAltU penniesAltV := isVectorSystem_penniesAlt

/-! ### Maxima and minima of finite vectors -/

section Finite

variable [Finite I] [Finite J]

/-- Every entry is at most the maximum. -/
theorem coord_le_max (v : I → ℝ) (i : I) : v i ≤ ⨆ i, v i :=
  le_ciSup (Set.finite_range v).bddAbove i

/-- The minimum is at most every entry. -/
theorem min_le_coord (u : J → ℝ) (j : J) : ⨅ j, u j ≤ u j :=
  ciInf_le (Set.finite_range u).bddBelow j

/-- Adding a constant to every entry adds it to the minimum. -/
theorem min_add_const [Nonempty J] (u : J → ℝ) (c : ℝ) : ⨅ j, (u j + c) = (⨅ j, u j) + c :=
  le_antisymm
    (sub_le_iff_le_add.mp (le_ciInf fun j =>
      sub_le_iff_le_add.mpr (min_le_coord (fun j => u j + c) j)))
    (le_ciInf fun j => add_le_add_left (min_le_coord u j) c)

/-- Deleting an entry that is not maximal leaves the maximum unchanged. -/
theorem max_delete (v : I → ℝ) {k i : I} (hk : v k ≠ ⨆ i, v i) (hi : v i = ⨆ i, v i) :
    ⨆ i : {i // i ≠ k}, v i = ⨆ i, v i := by
  have hik : i ≠ k := fun h => hk (h ▸ hi)
  have : Nonempty {i // i ≠ k} := ⟨⟨i, hik⟩⟩
  exact le_antisymm (ciSup_le fun i => coord_le_max v i)
    (hi ▸ coord_le_max (fun i : {i // i ≠ k} => v i) ⟨i, hik⟩)

/-- Deleting an entry that is not minimal leaves the minimum unchanged. -/
theorem min_delete (u : J → ℝ) {k j : J} (hk : u k ≠ ⨅ j, u j) (hj : u j = ⨅ j, u j) :
    ⨅ j : {j // j ≠ k}, u j = ⨅ j, u j := by
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  have : Nonempty {j // j ≠ k} := ⟨⟨j, hjk⟩⟩
  exact le_antisymm (hj ▸ min_le_coord (fun j : {j // j ≠ k} => u j) ⟨j, hjk⟩)
    (le_ciInf fun j => min_le_coord u j)

/-- The minimum is at most every weighted average. -/
theorem min_le_average (y : MixedStrategy J) (u : J → ℝ) : ⨅ j, u j ≤ y.iConvexComb u :=
  (iConvexComb_const y _).symm.trans_le (iConvexComb_mono fun j _ => min_le_coord u j)

/-- Every weighted average is at most the maximum. -/
theorem average_le_max (x : MixedStrategy I) (v : I → ℝ) : x.iConvexComb v ≤ ⨆ i, v i :=
  (iConvexComb_mono fun i _ => coord_le_max v i).trans_eq (iConvexComb_const x _)

end Finite

/-! ### Solutions and value -/

/-- What the row player guarantees with `x` is at most what the column player concedes with `y`.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), inequality (1). -/
theorem inequality_one [Finite I] [Finite J] (A : Matrix I J ℝ) (x : MixedStrategy I)
    (y : MixedStrategy J) :
    ⨅ j, x.iConvexComb (fun i => A i j) ≤ ⨆ i, y.iConvexComb (fun j => A i j) := by
  calc ⨅ j, x.iConvexComb (fun i => A i j)
      ≤ y.iConvexComb fun j => x.iConvexComb fun i => A i j := min_le_average y _
    _ = x.iConvexComb fun i => y.iConvexComb fun j => A i j := iConvexComb_comm y x _
    _ ≤ _ := average_le_max x _

/-- Solutions in the sense of the paper are the saddle points of the library's mixed extension.
The minimizing column player comes first there. -/
theorem isSolution_iff_isSaddlePoint [Finite I] [Finite J] (A : Matrix I J ℝ)
    (x : MixedStrategy I) (y : MixedStrategy J) :
    IsSolution A x y ↔ (matrixGame A).mixedExtension.IsSaddlePoint y x := by
  have := x.nonempty
  have := y.nonempty
  constructor
  · intro h y' x'
    calc (matrixGame A).expectedCost y x'
        = x'.iConvexComb fun i => y.iConvexComb fun j => A i j :=
          (matrixGame A).expectedCost_eq_iConvexComb_right y x'
      _ ≤ ⨆ i, y.iConvexComb fun j => A i j := average_le_max x' _
      _ = ⨅ j, x.iConvexComb fun i => A i j := h.symm
      _ ≤ y'.iConvexComb fun j => x.iConvexComb fun i => A i j := min_le_average y' _
  · intro h
    refine le_antisymm (inequality_one A x y) (ciSup_le fun i => le_ciInf fun j => ?_)
    have := h (.single j) (.single i)
    simpa [ZeroSumGame.expectedCost_eq_iConvexComb_right, matrixGame,
      ZeroSumGame.mixedExtension] using this

/-- The minimax theorem: every finite nonempty matrix game has a solution. The paper quotes it
from von Neumann and Morgenstern, and here it comes from the library.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), p. 296. -/
theorem exists_isSolution [Finite I] [Finite J] [Nonempty I] [Nonempty J] (A : Matrix I J ℝ) :
    ∃ x y, IsSolution A x y := by
  obtain ⟨y, x, h⟩ := (matrixGame A).exists_mixed_saddlePoint
  exact ⟨x, y, (isSolution_iff_isSaddlePoint A x y).mpr h⟩

/-- At every solution, the row player's guarantee is the value. -/
theorem IsSolution.min_eq_value [Finite I] [Finite J] {A : Matrix I J ℝ} {x : MixedStrategy I}
    {y : MixedStrategy J} (h : IsSolution A x y) :
    ⨅ j, x.iConvexComb (fun i => A i j) = value A := by
  have := x.nonempty
  have := y.nonempty
  have hs := (isSolution_iff_isSaddlePoint A x y).mp h
  rw [value, ((matrixGame A).mixed_values_eq hs).1]
  apply le_antisymm
  · exact min_le_average y fun j => x.iConvexComb fun i => A i j
  · refine le_ciInf fun j => ?_
    have := hs (.single j) x
    simpa [ZeroSumGame.expectedCost, matrixGame, ZeroSumGame.mixedExtension] using this

/-- At every solution, the column player's guarantee is the value. -/
theorem IsSolution.max_eq_value [Finite I] [Finite J] {A : Matrix I J ℝ} {x : MixedStrategy I}
    {y : MixedStrategy J} (h : IsSolution A x y) :
    ⨆ i, y.iConvexComb (fun j => A i j) = value A :=
  Eq.trans (Eq.symm h) h.min_eq_value

/-! ### Elementary properties of steps -/

section Steps

variable {r : Rule} {A : Matrix I J ℝ} {U : ℕ → J → ℝ} {V : ℕ → I → ℝ} {t : ℕ}

/-- The column player never reads beyond time `t + 1`. -/
theorem Rule.readTime_le (r : Rule) (t : ℕ) : r.readTime t ≤ t + 1 := by
  cases r <;> simp [Rule.readTime]

/-- Both rules are invariant under a shift of time. -/
theorem Rule.readTime_add (r : Rule) (s t : ℕ) : r.readTime (s + t) = s + r.readTime t := by
  cases r <;> simp [Rule.readTime, add_assoc]

/-- A step remains a step when time is counted from `s`. -/
theorem IsStep.shift {s : ℕ} (h : IsStep r A U V (s + t)) :
    IsStep r A (fun t => U (s + t)) (fun t => V (s + t)) t := by
  obtain ⟨i, j, hi, hj, hU, hV⟩ := h
  rw [r.readTime_add] at hj
  exact ⟨i, j, hi, hj, hU, hV⟩

/-- Adding the same constant to all entries of `U` changes no choice. -/
theorem IsStep.add_const [Finite J] (h : IsStep r A U V t) (c : ℝ) :
    IsStep r A (fun t j => U t j + c) V t := by
  obtain ⟨i, j, hi, hj, hU, hV⟩ := h
  have : Nonempty J := ⟨j⟩
  refine ⟨i, j, hi, ?_, ?_, hV⟩
  · exact (congrArg (· + c) hj).trans (min_add_const _ c).symm
  · ext j'
    simp only [hU, Pi.add_apply]
    ring

/-- A step is still a step after deleting a row that is not maximal at that time. -/
theorem IsStep.deleteRow [Finite I] (h : IsStep r A U V t) {k : I}
    (hk : V t k ≠ ⨆ i, V t i) :
    IsStep r (A.submatrix (Subtype.val : {i // i ≠ k} → I) id) U (fun t i => V t i) t := by
  obtain ⟨i, j, hi, hj, hU, hV⟩ := h
  refine ⟨⟨i, fun h => hk (h ▸ hi)⟩, j, hi.trans (max_delete (V t) hk hi).symm, hj, hU, ?_⟩
  ext i'
  simp [hV, Matrix.col]

/-- A step is still a step after deleting a column that is not minimal when it is read. -/
theorem IsStep.deleteCol [Finite J] (h : IsStep r A U V t) {k : J}
    (hk : U (r.readTime t) k ≠ ⨅ j, U (r.readTime t) j) :
    IsStep r (A.submatrix id (Subtype.val : {j // j ≠ k} → J)) (fun t j => U t j) V t := by
  obtain ⟨i, j, hi, hj, hU, hV⟩ := h
  refine ⟨i, ⟨j, fun h => hk (h ▸ hj)⟩, hi, hj.trans (min_delete _ hk hj).symm, ?_, hV⟩
  ext j'
  simp [hU, Matrix.row]

variable {a : ℝ} {T : ℕ}

/-- In `t - s` steps no entry of `U` moves by more than `a * (t - s)`. -/
theorem abs_U_sub_le (ha : ∀ i j, |A i j| ≤ a) (h : ∀ t < T, IsStep r A U V t) {s : ℕ}
    (hst : s ≤ t) (htT : t ≤ T) (j : J) : |U t j - U s j| ≤ a * (t - s) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    obtain ⟨i, _, _, _, hU, _⟩ := h t htT
    have h1 := ih (by lia)
    have h2 := ha i j
    rw [hU]
    push_cast
    calc |(U t + A.row i) j - U s j| = |(U t j - U s j) + A i j| := by
          simp only [Pi.add_apply, Matrix.row]; congr 1; ring
      _ ≤ |U t j - U s j| + |A i j| := abs_add_le _ _
      _ ≤ a * (t + 1 - s) := by linarith

/-- In `t - s` steps no entry of `V` moves by more than `a * (t - s)`. -/
theorem abs_V_sub_le (ha : ∀ i j, |A i j| ≤ a) (h : ∀ t < T, IsStep r A U V t) {s : ℕ}
    (hst : s ≤ t) (htT : t ≤ T) (i : I) : |V t i - V s i| ≤ a * (t - s) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    obtain ⟨_, j, _, _, _, hV⟩ := h t htT
    have h1 := ih (by lia)
    have h2 := ha i j
    rw [hV]
    push_cast
    calc |(V t + A.col j) i - V s i| = |(V t i - V s i) + A i j| := by
          simp only [Pi.add_apply, Matrix.col, Matrix.transpose_apply]; congr 1; ring
      _ ≤ |V t i - V s i| + |A i j| := abs_add_le _ _
      _ ≤ a * (t + 1 - s) := by linarith

/-- After `T` steps, `U` has gained the `T` chosen rows and `V` the `T` chosen columns. -/
theorem exists_choices (h : ∀ t < T, IsStep r A U V t) :
    ∃ (p : Fin T → I) (q : Fin T → J),
      (∀ j, U T j = U 0 j + ∑ t, A (p t) j) ∧ ∀ i, V T i = V 0 i + ∑ t, A i (q t) := by
  have hstep (t : Fin T) := h t t.2
  choose p q _ _ hU hV using hstep
  refine ⟨p, q, fun j => ?_, fun i => ?_⟩
  · have : ∑ t : Fin T, A (p t) j = ∑ t : Fin T, (U (t + 1) j - U t j) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hU t]; simp [Matrix.row]
    rw [this, Fin.sum_univ_eq_sum_range (fun t => U (t + 1) j - U t j),
      Finset.sum_range_sub (fun t => U t j)]
    ring
  · have : ∑ t : Fin T, A i (q t) = ∑ t : Fin T, (V (t + 1) i - V t i) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hV t]; simp [Matrix.col]
    rw [this, Fin.sum_univ_eq_sum_range (fun t => V (t + 1) i - V t i),
      Finset.sum_range_sub (fun t => V t i)]
    ring

/-- After `T > 0` steps, `U(T) - U(0)` is `T` times a mixture of rows and `V(T) - V(0)` is `T`
times a mixture of columns.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), proof of Lemma 1. -/
theorem exists_mixtures (hT : 0 < T) (h : ∀ t < T, IsStep r A U V t) :
    ∃ (x : MixedStrategy I) (y : MixedStrategy J),
      (∀ j, U T j = U 0 j + T * x.iConvexComb fun i => A i j) ∧
        ∀ i, V T i = V 0 i + T * y.iConvexComb fun j => A i j := by
  obtain ⟨p, q, hU, hV⟩ := exists_choices h
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  refine ⟨empiricalLaw p, empiricalLaw q, fun j => ?_, fun i => ?_⟩
  · rw [hU, iConvexComb_empiricalLaw, Fintype.card_fin, mul_div_cancel₀ _ hT']
  · rw [hV, iConvexComb_empiricalLaw, Fintype.card_fin, mul_div_cancel₀ _ hT']

end Steps

/-! ### Lemma 1 -/

section LemmaOne

variable [Finite I] [Finite J] {r : Rule} {A : Matrix I J ℝ} {U : ℕ → J → ℝ} {V : ℕ → I → ℝ}
  {a : ℝ} {T : ℕ}

/-- `max V(T) ≥ min V(0) + T v`.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), proof of Lemma 1. -/
theorem max_V_ge (h : ∀ t < T, IsStep r A U V t) [Nonempty I] [Nonempty J] :
    (⨅ i, V 0 i) + T * value A ≤ ⨆ i, V T i := by
  obtain ⟨x, y, hxy⟩ := exists_isSolution A
  have key : ∀ t ≤ T, (⨅ i, V 0 i) + t * value A ≤ x.iConvexComb (V t) := by
    intro t ht
    induction t with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using min_le_average x (V 0)
    | succ t ih =>
      obtain ⟨_, j, _, _, _, hV⟩ := h t ht
      have h1 := ih (by lia)
      have h2 : value A ≤ x.iConvexComb fun i => A i j :=
        hxy.min_eq_value ▸ min_le_coord (fun j => x.iConvexComb fun i => A i j) j
      have h3 : x.iConvexComb (V (t + 1)) =
          x.iConvexComb (V t) + x.iConvexComb fun i => A i j := by
        rw [hV]; exact iConvexComb_add x (V t) fun i => A i j
      rw [h3]; push_cast; linarith
  exact (key T le_rfl).trans (average_le_max x (V T))

/-- `min U(T) ≤ max U(0) + T v`.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), proof of Lemma 1. -/
theorem min_U_le (h : ∀ t < T, IsStep r A U V t) [Nonempty I] [Nonempty J] :
    ⨅ j, U T j ≤ (⨆ j, U 0 j) + T * value A := by
  obtain ⟨x, y, hxy⟩ := exists_isSolution A
  have key : ∀ t ≤ T, y.iConvexComb (U t) ≤ (⨆ j, U 0 j) + t * value A := by
    intro t ht
    induction t with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using average_le_max y (U 0)
    | succ t ih =>
      obtain ⟨i, _, _, _, hU, _⟩ := h t ht
      have h1 := ih (by lia)
      have h2 : y.iConvexComb (fun j => A i j) ≤ value A :=
        hxy.max_eq_value ▸ coord_le_max (fun i => y.iConvexComb fun j => A i j) i
      have h3 : y.iConvexComb (U (t + 1)) =
          y.iConvexComb (U t) + y.iConvexComb fun j => A i j := by
        rw [hU]; exact iConvexComb_add y (U t) fun j => A i j
      rw [h3]; push_cast; linarith
  exact (min_le_average y (U T)).trans (key T le_rfl)

/-- The gap is bounded below by a constant that depends only on the starting vectors. -/
theorem gap_ge (h : ∀ t, IsStep r A U V t) (t : ℕ) :
    (⨅ i, V 0 i) - (⨆ j, U 0 j) ≤ gap U V t := by
  obtain ⟨i, j, _⟩ := h 0
  have : Nonempty I := ⟨i⟩
  have : Nonempty J := ⟨j⟩
  have h1 := max_V_ge (T := t) fun t _ => h t
  have h2 := min_U_le (T := t) fun t _ => h t
  unfold gap
  linarith

/-- A gap that starts at zero grows by at most `2 a` per step. -/
theorem gap_le_of_step (ha : ∀ i j, |A i j| ≤ a) {T : ℕ} (hinit : ⨅ j, U 0 j = ⨆ i, V 0 i)
    (h : ∀ t < T, IsStep r A U V t) : gap U V T ≤ 2 * a * T := by
  rcases Nat.eq_zero_or_pos T with rfl | h0
  · simp [gap, hinit]
  obtain ⟨i, j, _⟩ := h 0 h0
  have : Nonempty I := ⟨i⟩
  have : Nonempty J := ⟨j⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := V T)
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := U T)
  have h1 := (abs_le.mp (abs_V_sub_le ha h (Nat.zero_le T) le_rfl i)).2
  have h2 := (abs_le.mp (abs_U_sub_le ha h (Nat.zero_le T) le_rfl j)).1
  have h3 := coord_le_max (V 0) i
  have h4 := min_le_coord (U 0) j
  unfold gap
  rw [← hi, ← hj]
  push_cast at h1 h2
  linarith

/-- The lower limit of `(max V(t) - min U(t)) / t` is nonnegative.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), Lemma 1. -/
theorem lemma1 (h : IsVectorSystem r A U V) :
    0 ≤ liminf (fun t : ℕ => gap U V t / t) atTop := by
  obtain ⟨a, ha⟩ : ∃ a, ∀ i j, |A i j| ≤ a := by
    obtain ⟨a, ha⟩ := (Set.finite_range fun p : I × J => |A p.1 p.2|).bddAbove
    exact ⟨a, fun i j => ha ⟨(i, j), rfl⟩⟩
  have hbdd : IsBoundedUnder (· ≤ ·) atTop fun t : ℕ => gap U V t / t := by
    refine isBoundedUnder_of_eventually_le (a := 2 * a) ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [div_le_iff₀ (by exact_mod_cast ht)]
    exact gap_le_of_step ha h.init fun t _ => h.step t
  refine le_of_forall_lt fun b hb => ?_
  obtain ⟨c, hbc, hc⟩ := exists_between hb
  refine hbc.trans_le (le_liminf_of_le hbdd.isCoboundedUnder_ge ?_)
  have hz := tendsto_const_div_atTop_nhds_zero_nat ((⨅ i, V 0 i) - ⨆ j, U 0 j)
  filter_upwards [(tendsto_order.1 hz).1 c hc] with t ht
  exact ht.le.trans (by gcongr; exact gap_ge h.step t)

end LemmaOne

/-! ### Lemmas 2 and 3 -/

section Eligible

variable [Finite I] [Finite J] {r : Rule} {A : Matrix I J ℝ} {U : ℕ → J → ℝ} {V : ℕ → I → ℝ}
  {a : ℝ} {s t T : ℕ}

omit [Finite I] in
/-- If every column is eligible in `(s, s + t)`, the entries of `U(s + t)` differ by at most
`2 a t`. Any bound `a` on the absolute entries of `A` will do.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), Lemma 2, first part. -/
theorem lemma2_U (ha : ∀ i j, |A i j| ≤ a) (h : ∀ t' < s + t, IsStep r A U V t')
    (hc : ∀ j, ColEligible U s (s + t) j) :
    (⨆ j, U (s + t) j) - ⨅ j, U (s + t) j ≤ 2 * a * t := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · rcases Nat.eq_zero_or_pos (s + t) with h0 | h0
    · have : t = 0 := by lia
      simp [this]
    · obtain ⟨_, j, _⟩ := h 0 h0
      exact hJ.elim j
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := U (s + t))
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := U (s + t))
  obtain ⟨t', hs, ht', he⟩ := hc j
  have h1 := (abs_le.mp (abs_U_sub_le ha h ht' le_rfl j)).2
  have h2 := (abs_le.mp (abs_U_sub_le ha h ht' le_rfl j₀)).1
  have h3 := min_le_coord (U t') j₀
  have h4 : a * ((s + t : ℕ) - t') ≤ a * t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · have : t' = s := by lia
      simp [this, h0]
    · obtain ⟨i, j, _⟩ := h 0 (by lia)
      have := (abs_nonneg _).trans (ha i j)
      have : (s : ℝ) ≤ t' := by exact_mod_cast hs
      push_cast
      gcongr
      linarith
  rw [← hj, ← hj₀]
  linarith

omit [Finite J] in
/-- If every row is eligible in `(s, s + t)`, the entries of `V(s + t)` differ by at most
`2 a t`.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), Lemma 2, second part. -/
theorem lemma2_V (ha : ∀ i j, |A i j| ≤ a) (h : ∀ t' < s + t, IsStep r A U V t')
    (hr : ∀ i, RowEligible V s (s + t) i) :
    (⨆ i, V (s + t) i) - ⨅ i, V (s + t) i ≤ 2 * a * t := by
  rcases isEmpty_or_nonempty I with hI | hI
  · rcases Nat.eq_zero_or_pos (s + t) with h0 | h0
    · have : t = 0 := by lia
      simp [this]
    · obtain ⟨i, _⟩ := h 0 h0
      exact hI.elim i
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := V (s + t))
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := V (s + t))
  obtain ⟨t', hs, ht', he⟩ := hr i
  have h1 := (abs_le.mp (abs_V_sub_le ha h ht' le_rfl i)).1
  have h2 := (abs_le.mp (abs_V_sub_le ha h ht' le_rfl i₀)).2
  have h3 := coord_le_max (V t') i₀
  have h4 : a * ((s + t : ℕ) - t') ≤ a * t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · have : t' = s := by lia
      simp [this, h0]
    · obtain ⟨i, j, _⟩ := h 0 (by lia)
      have := (abs_nonneg _).trans (ha i j)
      have : (s : ℝ) ≤ t' := by exact_mod_cast hs
      push_cast
      gcongr
      linarith
  rw [← hi, ← hi₀]
  linarith

/-- `min V(T) ≤ max U(T)`, because both sides are compared with the total payoff of the chosen
rows against the chosen columns.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), proof of Lemma 3. -/
theorem min_V_le_max_U (hinit : ⨅ j, U 0 j = ⨆ i, V 0 i) (h : ∀ t < T, IsStep r A U V t)
    [Nonempty I] [Nonempty J] : ⨅ i, V T i ≤ ⨆ j, U T j := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨j⟩ := ‹Nonempty J›
    linarith [min_le_coord (V 0) i, coord_le_max (V 0) i, min_le_coord (U 0) j,
      coord_le_max (U 0) j]
  obtain ⟨p, q, sumU, sumV⟩ := exists_choices h
  have h1 : (T : ℝ) * ⨅ i, V T i ≤ T * (⨆ i, V 0 i) + ∑ l, ∑ t, A (p l) (q t) := by
    calc (T : ℝ) * ⨅ i, V T i = ∑ _l : Fin T, ⨅ i, V T i := by simp
      _ ≤ ∑ l, ((⨆ i, V 0 i) + ∑ t, A (p l) (q t)) := by
          refine Finset.sum_le_sum fun l _ => (min_le_coord (V T) (p l)).trans ?_
          rw [sumV]
          linarith [coord_le_max (V 0) (p l)]
      _ = _ := by simp [Finset.sum_add_distrib]
  have h2 : (T : ℝ) * (⨅ j, U 0 j) + ∑ l, ∑ t, A (p l) (q t) ≤ T * ⨆ j, U T j := by
    calc _ = ∑ t, ((⨅ j, U 0 j) + ∑ l, A (p l) (q t)) := by
          rw [Finset.sum_comm]; simp [Finset.sum_add_distrib]
      _ ≤ ∑ _t : Fin T, ⨆ j, U T j := by
          refine Finset.sum_le_sum fun t _ => le_trans ?_ (coord_le_max (U T) (q t))
          rw [sumU]
          linarith [min_le_coord (U 0) (q t)]
      _ = _ := by simp
  rw [hinit] at h2
  exact le_of_mul_le_mul_left (h1.trans h2) (by exact_mod_cast hT)

/-- If all rows and columns are eligible in `(s, s + t)`, then the gap at time `s + t` is at most
`4 a t`.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), Lemma 3. -/
theorem lemma3 (ha : ∀ i j, |A i j| ≤ a) (hinit : ⨅ j, U 0 j = ⨆ i, V 0 i)
    (h : ∀ t' < s + t, IsStep r A U V t') (hr : ∀ i, RowEligible V s (s + t) i)
    (hc : ∀ j, ColEligible U s (s + t) j) :
    gap U V (s + t) ≤ 4 * a * t := by
  have h1 := lemma2_U ha h hc
  have h2 := lemma2_V ha h hr
  unfold gap
  rcases Nat.eq_zero_or_pos (s + t) with h0 | h0
  · have : t = 0 := by lia
    rw [h0, hinit]; simp [this]
  obtain ⟨i, j, _⟩ := h 0 h0
  have : Nonempty I := ⟨i⟩
  have : Nonempty J := ⟨j⟩
  linarith [min_V_le_max_U hinit h]

end Eligible

/-! ### Lemma 4 -/

section LemmaFour

variable [Finite I] [Finite J] {r : Rule} {A : Matrix I J ℝ} {U : ℕ → J → ℝ} {V : ℕ → I → ℝ}

/-- Inequality (3) when a row `k` is not eligible in `(s, s + T)`. The hypothesis `sub` is the
induction hypothesis for the matrix without row `k`, over the first `T` steps only.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), proof of Lemma 4. -/
theorem inequality_three_row {k : I} {s T : ℕ} {δ : ℝ} (hT : 0 < T)
    (sub : ∀ U' V', ⨅ j, U' 0 j = ⨆ i, V' 0 i →
      (∀ t < T, IsStep r (A.submatrix (Subtype.val : {i // i ≠ k} → I) id) U' V' t) →
      gap U' V' T < δ)
    (h : ∀ t < s + T, IsStep r A U V t) (hk : ¬ RowEligible V s (s + T) k) :
    gap U V (s + T) < gap U V s + δ := by
  have hne (t : ℕ) (ht : t ≤ T) : V (s + t) k ≠ ⨆ i, V (s + t) i := fun he =>
    hk ⟨s + t, by lia, by lia, he⟩
  obtain ⟨i₀, j₀, _⟩ := h s (by lia)
  have : Nonempty I := ⟨i₀⟩
  have : Nonempty J := ⟨j₀⟩
  have hmax (t : ℕ) (ht : t ≤ T) : ⨆ i : {i // i ≠ k}, V (s + t) i = ⨆ i, V (s + t) i := by
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := V (s + t))
    exact max_delete _ (hne t ht) hi
  have := sub (fun t j => U (s + t) j + gap U V s) (fun t i => V (s + t) i)
    (by rw [hmax 0 (by lia), min_add_const]; simp [gap])
    (fun t ht => ((h (s + t) (by lia)).shift.add_const _).deleteRow (hne t ht.le))
  unfold gap at this ⊢
  rw [hmax T le_rfl, min_add_const] at this
  linarith

omit [Finite I] in
/-- Inequality (3) when a column `k` is not eligible in `(s, s + T)`.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), proof of Lemma 4. -/
theorem inequality_three_col {k : J} {s T : ℕ} {δ : ℝ} (hT : 0 < T)
    (sub : ∀ U' V', ⨅ j, U' 0 j = ⨆ i, V' 0 i →
      (∀ t < T, IsStep r (A.submatrix id (Subtype.val : {j // j ≠ k} → J)) U' V' t) →
      gap U' V' T < δ)
    (h : ∀ t < s + T, IsStep r A U V t) (hk : ¬ ColEligible U s (s + T) k) :
    gap U V (s + T) < gap U V s + δ := by
  have hne (t : ℕ) (ht : t ≤ T) : U (s + t) k ≠ ⨅ j, U (s + t) j := fun he =>
    hk ⟨s + t, by lia, by lia, he⟩
  obtain ⟨i₀, j₀, _⟩ := h s (by lia)
  have : Nonempty I := ⟨i₀⟩
  have : Nonempty J := ⟨j₀⟩
  have hmin (t : ℕ) (ht : t ≤ T) : ⨅ j : {j // j ≠ k}, U (s + t) j = ⨅ j, U (s + t) j := by
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := U (s + t))
    exact min_delete _ (hne t ht) hj
  have hJ : Nonempty {j // j ≠ k} := by
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := U s)
    exact ⟨j, fun e => hne 0 (by lia) (e ▸ hj)⟩
  have := sub (fun t j => U (s + t) j + gap U V s) (fun t i => V (s + t) i)
    (by rw [min_add_const (fun j : {j // j ≠ k} => U (s + 0) j), hmin 0 (by lia)]; simp [gap])
    (fun t ht => ((h (s + t) (by lia)).shift.deleteCol
      (hne _ ((r.readTime_le t).trans ht))).add_const _)
  unfold gap at this ⊢
  rw [min_add_const (fun j : {j // j ≠ k} => U (s + T) j), hmin T le_rfl] at this
  linarith

end LemmaFour

/-- Lemma 4 for sequences that follow the method during their first `T` steps only. The induction
is on the number of rows and columns. Working up to a finite time avoids having to extend a
restricted path to a full vector system. -/
theorem lemma4_finite_horizon (r : Rule) (n : ℕ) : ∀ {I : Type u} {J : Type v} [Finite I] [Finite J]
    (_ : Nat.card I + Nat.card J = n) (A : Matrix I J ℝ) {ε : ℝ} (_ : 0 < ε),
    ∃ t₀ : ℕ, ∀ (U : ℕ → J → ℝ) (V : ℕ → I → ℝ) (T : ℕ), t₀ ≤ T →
      ⨅ j, U 0 j = ⨆ i, V 0 i → (∀ t < T, IsStep r A U V t) → gap U V T < ε * T := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro I J _ _ hn A ε hε
  have hrow (k : I) := ih (Nat.card {i // i ≠ k} + Nat.card J)
    (by have := Finite.card_subtype_lt (p := fun i => i ≠ k) (x := k) (by simp); lia)
    rfl (A.submatrix (Subtype.val : {i // i ≠ k} → I) id) (half_pos hε)
  have hcol (k : J) := ih (Nat.card I + Nat.card {j // j ≠ k})
    (by have := Finite.card_subtype_lt (p := fun j => j ≠ k) (x := k) (by simp); lia)
    rfl (A.submatrix id (Subtype.val : {j // j ≠ k} → J)) (half_pos hε)
  choose tI hI using hrow
  choose tJ hJ using hcol
  obtain ⟨M, hM⟩ := (Set.finite_range tI).bddAbove
  obtain ⟨M', hM'⟩ := (Set.finite_range tJ).bddAbove
  obtain ⟨a, ha⟩ : ∃ a, ∀ i j, |A i j| ≤ a := by
    obtain ⟨a, ha⟩ := (Set.finite_range fun p : I × J => |A p.1 p.2|).bddAbove
    exact ⟨a, fun i j => ha ⟨(i, j), rfl⟩⟩
  let S := max M M' + 1
  have hS : 0 < S := Nat.succ_pos _
  have hSI (k : I) : tI k ≤ S := (hM ⟨k, rfl⟩).trans (by simp only [S]; lia)
  have hSJ (k : J) : tJ k ≤ S := (hM' ⟨k, rfl⟩).trans (by simp only [S]; lia)
  refine ⟨⌈8 * a * S / ε⌉₊ + 1, fun U V T hT hinit h => ?_⟩
  obtain ⟨i₀, j₀, _⟩ := h 0 (by lia)
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha i₀ j₀)
  have key (q : ℕ) : T % S + q * S ≤ T →
      gap U V (T % S + q * S) ≤ 4 * a * S + q * (ε / 2 * S) := by
    induction q with
    | zero =>
      intro hq
      have h1 := gap_le_of_step (T := T % S + 0 * S) ha hinit fun t ht => h t (by lia)
      have h2 : ((T % S + 0 * S : ℕ) : ℝ) ≤ S := by
        simpa using (Nat.mod_lt T hS).le
      have h3 : 2 * a * ((T % S + 0 * S : ℕ) : ℝ) ≤ 2 * a * S := by gcongr
      have h4 : 0 ≤ a * S := by positivity
      simp only [Nat.cast_zero, zero_mul, add_zero] at h1 h3 ⊢
      linarith
    | succ q iq =>
      intro hq
      have e : T % S + (q + 1) * S = (T % S + q * S) + S := by ring
      rw [e] at hq ⊢
      have h1 := iq (by lia)
      have hs : ∀ t < T % S + q * S + S, IsStep r A U V t := fun t ht => h t (by lia)
      have hpos : 0 ≤ (q + 1 : ℝ) * (ε / 2 * S) := by positivity
      push_cast
      by_cases hr : ∀ i, RowEligible V (T % S + q * S) (T % S + q * S + S) i
      · by_cases hc : ∀ j, ColEligible U (T % S + q * S) (T % S + q * S + S) j
        · linarith [lemma3 ha hinit hs hr hc]
        · push Not at hc
          obtain ⟨k, hk⟩ := hc
          have := inequality_three_col hS (fun U' V' => hJ k U' V' S (hSJ k)) hs hk
          linarith
      · push Not at hr
        obtain ⟨k, hk⟩ := hr
        have := inequality_three_row hS (fun U' V' => hI k U' V' S (hSI k)) hs hk
        linarith
  have hdiv : T % S + T / S * S = T := Nat.mod_add_div' T S
  have h1 := key (T / S) hdiv.le
  rw [hdiv] at h1
  have h2 : ((T / S : ℕ) : ℝ) * S ≤ T := by exact_mod_cast Nat.div_mul_le_self T S
  have h3 : 8 * a * S / ε < T := (Nat.le_ceil _).trans_lt (by exact_mod_cast hT)
  rw [div_lt_iff₀ hε] at h3
  nlinarith

/-- For every `ε > 0` there is one time `t₀`, valid for all vector systems of `A`, after which the
gap is less than `ε t`.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), Lemma 4. -/
theorem lemma4 [Finite I] [Finite J] (r : Rule) (A : Matrix I J ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℕ, ∀ U V, IsVectorSystem r A U V → ∀ t ≥ t₀, gap U V t < ε * t := by
  obtain ⟨t₀, h⟩ := lemma4_finite_horizon r _ rfl A hε
  exact ⟨t₀, fun U V hs t ht => h U V t ht hs.init fun t _ => hs.step t⟩

/-! ### The theorem -/

section Main

variable [Finite I] [Finite J] {r : Rule} {A : Matrix I J ℝ} {U : ℕ → J → ℝ} {V : ℕ → I → ℝ}

omit [Finite I] in
/-- Adding a constant to `U` turns any path of the method into a vector system. -/
theorem IsVectorSystem.of_step (h : ∀ t, IsStep r A U V t) :
    IsVectorSystem r A (fun t j => U t j + gap U V 0) V where
  init := by
    obtain ⟨_, j, _⟩ := h 0
    have : Nonempty J := ⟨j⟩
    rw [min_add_const]; simp [gap]
  step t := (h t).add_const _

/-- The gap divided by `t` tends to zero from any starting vectors. -/
theorem tendsto_gap_of_step (h : ∀ t, IsStep r A U V t) :
    Tendsto (fun t : ℕ => gap U V t / t) atTop (𝓝 0) := by
  obtain ⟨_, j, _⟩ := h 0
  have : Nonempty J := ⟨j⟩
  have hz (c : ℝ) := tendsto_const_div_atTop_nhds_zero_nat c
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [(tendsto_order.1 (hz ((⨅ i, V 0 i) - ⨆ j, U 0 j))).1 b hb] with t ht
    exact ht.trans_le (by gcongr; exact gap_ge h t)
  · intro b hb
    obtain ⟨t₀, h4⟩ := lemma4 r A (half_pos hb)
    filter_upwards [(tendsto_order.1 (hz (gap U V 0))).2 (b / 2) (half_pos hb),
      eventually_ge_atTop t₀, eventually_gt_atTop 0] with t h1 h2 h3
    have h5 := h4 _ _ (IsVectorSystem.of_step h) t h2
    have ht : (0 : ℝ) < t := by exact_mod_cast h3
    have h6 : gap (fun t j => U t j + gap U V 0) V t = gap U V t - gap U V 0 := by
      conv_lhs => unfold gap
      rw [min_add_const]
      unfold gap
      ring
    rw [h6] at h5
    rw [div_lt_iff₀ ht] at h1 ⊢
    linarith

/-- Robinson's theorem without the normalization `min U(0) = max V(0)`. -/
theorem main_theorem_of_step (h : ∀ t, IsStep r A U V t) :
    Tendsto (fun t : ℕ => (⨅ j, U t j) / t) atTop (𝓝 (value A)) ∧
      Tendsto (fun t : ℕ => (⨆ i, V t i) / t) atTop (𝓝 (value A)) := by
  obtain ⟨i, j, _⟩ := h 0
  have : Nonempty I := ⟨i⟩
  have : Nonempty J := ⟨j⟩
  have hz (c : ℝ) := tendsto_const_div_atTop_nhds_zero_nat c
  have hg := tendsto_gap_of_step h
  have hV : Tendsto (fun t : ℕ => (⨆ i, V t i) / t) atTop (𝓝 (value A)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun t : ℕ => (⨅ i, V 0 i) / t + value A)
      (h := fun t : ℕ => gap U V t / t + (⨆ j, U 0 j) / t + value A)
      (by simpa using (hz (⨅ i, V 0 i)).add_const (value A))
      (by simpa using (hg.add (hz (⨆ j, U 0 j))).add_const (value A)) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have ht : (0 : ℝ) < t := by exact_mod_cast ht
      have := max_V_ge (T := t) fun t _ => h t
      rw [le_div_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
      linarith
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have ht : (0 : ℝ) < t := by exact_mod_cast ht
      have := min_U_le (T := t) fun t _ => h t
      rw [div_le_iff₀ ht, add_mul, add_mul, div_mul_cancel₀ _ ht.ne', div_mul_cancel₀ _ ht.ne']
      unfold gap
      linarith
  refine ⟨?_, hV⟩
  have := hV.sub hg
  rw [sub_zero] at this
  refine this.congr fun t => ?_
  rw [← sub_div]
  unfold gap
  ring

/-- Robinson's theorem. For every vector system of either kind, `min U(t) / t` and `max V(t) / t`
both converge to the value of the game.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), Theorem, p. 297. -/
theorem main_theorem (h : IsVectorSystem r A U V) :
    Tendsto (fun t : ℕ => (⨅ j, U t j) / t) atTop (𝓝 (value A)) ∧
      Tendsto (fun t : ℕ => (⨆ i, V t i) / t) atTop (𝓝 (value A)) :=
  main_theorem_of_step h.step

/-- From zero vectors, `min U(t) / t ≤ v ≤ max V(t') / t'` for all positive `t` and `t'`.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), p. 297. -/
theorem zero_start_bounds (h : IsVectorSystem r A U V) (hU : U 0 = 0) (hV : V 0 = 0) {t t' : ℕ}
    (ht : 0 < t) (ht' : 0 < t') :
    (⨅ j, U t j) / t ≤ value A ∧ value A ≤ (⨆ i, V t' i) / t' := by
  obtain ⟨i, j, _⟩ := h.step 0
  have : Nonempty I := ⟨i⟩
  have : Nonempty J := ⟨j⟩
  have h1 := min_U_le (T := t) fun t _ => h.step t
  have h2 := max_V_ge (T := t') fun t _ => h.step t
  simp only [hU, hV, Pi.zero_apply, ciSup_const, ciInf_const, zero_add] at h1 h2
  exact ⟨(div_le_iff₀' (by exact_mod_cast ht)).mpr h1,
    (le_div_iff₀' (by exact_mod_cast ht')).mpr h2⟩

omit [Finite I] [Finite J] in
/-- From zero vectors, if the two bounds agree for some `t` and `t'`, then the frequencies of the
chosen rows and columns solve the game.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), p. 297. -/
theorem zero_start_solution (h : IsVectorSystem r A U V) (hU : U 0 = 0) (hV : V 0 = 0) {t t' : ℕ}
    (ht : 0 < t) (ht' : 0 < t') (he : (⨅ j, U t j) / t = (⨆ i, V t' i) / t') :
    ∃ x y, IsSolution A x y ∧ (∀ j, U t j = t * x.iConvexComb fun i => A i j) ∧
      ∀ i, V t' i = t' * y.iConvexComb fun j => A i j := by
  obtain ⟨x, _, hx, _⟩ := exists_mixtures ht fun t _ => h.step t
  obtain ⟨_, y, _, hy⟩ := exists_mixtures ht' fun t _ => h.step t
  simp only [hU, hV, Pi.zero_apply, zero_add] at hx hy
  refine ⟨x, y, ?_, hx, hy⟩
  have h1 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have h2 : (t' : ℝ) ≠ 0 := by exact_mod_cast ht'.ne'
  simp only [hx, hy] at he
  rwa [← Real.mul_iInf_of_nonneg t.cast_nonneg, ← Real.mul_iSup_of_nonneg t'.cast_nonneg,
    mul_div_cancel_left₀ _ h1, mul_div_cancel_left₀ _ h2] at he

end Main

/-- Vector systems of either kind can be built recursively from any starting vectors with
`min U(0) = max V(0)`.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), p. 297. -/
theorem exists_isVectorSystem [Finite I] [Finite J] [Nonempty I] [Nonempty J] (r : Rule)
    (A : Matrix I J ℝ) (u : J → ℝ) (v : I → ℝ) (huv : ⨅ j, u j = ⨆ i, v i) :
    ∃ U V, IsVectorSystem r A U V ∧ U 0 = u ∧ V 0 = v := by
  choose f hf using fun v : I → ℝ => exists_eq_ciSup_of_finite (f := v)
  choose g hg using fun u : J → ℝ => exists_eq_ciInf_of_finite (f := u)
  let next (z : (J → ℝ) × (I → ℝ)) : (J → ℝ) × (I → ℝ) :=
    (z.1 + A.row (f z.2), z.2 + A.col (g (match r with
      | .simultaneous => z.1
      | .alternating => z.1 + A.row (f z.2))))
  let z (t : ℕ) : (J → ℝ) × (I → ℝ) := next^[t] (u, v)
  have hz (t : ℕ) : z (t + 1) = next (z t) := Function.iterate_succ_apply' next t (u, v)
  refine ⟨fun t => (z t).1, fun t => (z t).2, ⟨huv, fun t => ?_⟩, rfl, rfl⟩
  refine ⟨f (z t).2, _, hf _, ?_, congrArg Prod.fst (hz t), congrArg Prod.snd (hz t)⟩
  cases r
  · exact hg _
  · simp only [Rule.readTime, hz]
    exact hg _

/-! ### Fictitious play in the sense of GameTheoryLib -/

section FictitiousPlay

open TwoPlayerGame StrategicGame

variable {I J : Type u} [Finite I] [Finite J] (A : Matrix I J ℝ)
  (s : ℕ → (matrixGame A).toStrategicGame.Profile)

/-- The row chosen in round `t`. The library's `.col` player is the maximizer, who picks rows. -/
def playedRow (t : ℕ) : I := s t .col

/-- The column chosen in round `t`. The library's `.row` player is the minimizer. -/
def playedCol (t : ℕ) : J := s t .row

/-- Sum of the rows played in rounds `0, …, t`. -/
noncomputable def playU (t : ℕ) (j : J) : ℝ := ∑ k ∈ Finset.range (t + 1), A (playedRow A s k) j

/-- Sum of the columns played in rounds `0, …, t`. -/
noncomputable def playV (t : ℕ) (i : I) : ℝ := ∑ k ∈ Finset.range (t + 1), A i (playedCol A s k)

/-- Against the beliefs after round `t`, column `j` pays the average of the entries of `playU`. -/
theorem payoff_against_beliefs_row (t : ℕ) (j : J) :
    (matrixGame A).toStrategicGame.expectedPayoff
      (deviate ((matrixGame A).toStrategicGame.beliefs s t) .row (.single j)) .row =
        -(playU A s t j / (t + 1)) := by
  refine ((matrixGame A).toTwoPlayerGame.expectedPayoff_beliefs_row s t j).trans ?_
  simp [ZeroSumGame.toTwoPlayerGame, matrixGame, playU, playedRow, neg_div]

/-- Against the beliefs after round `t`, row `i` earns the average of the entries of `playV`. -/
theorem payoff_against_beliefs_col (t : ℕ) (i : I) :
    (matrixGame A).toStrategicGame.expectedPayoff
      (deviate ((matrixGame A).toStrategicGame.beliefs s t) .col (.single i)) .col =
        playV A s t i / (t + 1) :=
  (matrixGame A).toTwoPlayerGame.expectedPayoff_beliefs_col s t i

/-- A fictitious play in the library's sense follows the simultaneous rule. -/
theorem isStep_of_isFictitiousPlay (hs : (matrixGame A).toStrategicGame.IsFictitiousPlay s)
    (t : ℕ) : IsStep .simultaneous A (playU A s) (playV A s) t := by
  have ht : (0 : ℝ) < t + 1 := by positivity
  rw [isFictitiousPlay_iff] at hs
  have : Nonempty I := ⟨playedRow A s 0⟩
  have : Nonempty J := ⟨playedCol A s 0⟩
  refine ⟨playedRow A s (t + 1), playedCol A s (t + 1), ?_, ?_, ?_, ?_⟩
  · refine le_antisymm (coord_le_max _ _) (ciSup_le fun i => ?_)
    have := hs t .col i
    rw [payoff_against_beliefs_col] at this
    erw [payoff_against_beliefs_col] at this
    exact (div_le_div_iff_of_pos_right ht).mp this
  · refine le_antisymm (le_ciInf fun j => ?_) (min_le_coord _ _)
    have := hs t .row j
    rw [payoff_against_beliefs_row] at this
    erw [payoff_against_beliefs_row] at this
    exact (div_le_div_iff_of_pos_right ht).mp (neg_le_neg_iff.mp this)
  · ext j; exact Finset.sum_range_succ _ _
  · ext i; exact Finset.sum_range_succ _ _

/-- A small average gap makes the beliefs an approximate equilibrium. -/
theorem isApproxNash_of_gap_le {t : ℕ} {ε : ℝ}
    (h : gap (playU A s) (playV A s) t / (t + 1) ≤ ε) :
    (matrixGame A).toStrategicGame.mixedExtension.IsApproxNashEquilibrium ε
      ((matrixGame A).toStrategicGame.beliefs s t) := by
  let G := (matrixGame A).toStrategicGame
  let μ := G.beliefs s t
  have ht : (0 : ℝ) < t + 1 := by positivity
  -- Each player's payoff is the average of the payoffs of their pure actions.
  have hdev (i) (p : MixedStrategy (G.strategy i)) := G.expectedPayoff_update μ i p
  have hself (i) : deviate μ i (μ i) = μ := Function.update_eq_self i μ
  have hrow (y : MixedStrategy J) :
      G.expectedPayoff (deviate μ .row y) .row ≤ -((⨅ j, playU A s t j) / (t + 1)) := by
    rw [hdev .row y]
    refine (iConvexComb_mono (g := fun _ => -((⨅ j, playU A s t j) / (t + 1)))
      fun j _ => ?_).trans_eq (iConvexComb_const y _)
    refine (payoff_against_beliefs_row A s t j).trans_le (neg_le_neg ?_)
    gcongr
    exact min_le_coord (playU A s t) (j : J)
  have hcol (x : MixedStrategy I) :
      G.expectedPayoff (deviate μ .col x) .col ≤ (⨆ i, playV A s t i) / (t + 1) := by
    rw [hdev .col x]
    refine (iConvexComb_mono (g := fun _ => (⨆ i, playV A s t i) / (t + 1))
      fun i _ => ?_).trans_eq (iConvexComb_const x _)
    refine (payoff_against_beliefs_col A s t i).trans_le ?_
    gcongr
    exact coord_le_max (playV A s t) (i : I)
  have hzero : G.expectedPayoff μ .row = -G.expectedPayoff μ .col := by
    let _ := Fintype.ofFinite I
    let _ := Fintype.ofFinite J
    refine ((matrixGame A).toTwoPlayerGame.expectedPayoff_row μ).trans ?_
    refine Eq.trans ?_ (congrArg Neg.neg
      ((matrixGame A).toTwoPlayerGame.expectedPayoff_col μ)).symm
    simp [ZeroSumGame.toTwoPlayerGame]
  have h1 := hrow (μ .row)
  have h2 := hcol (μ .col)
  rw [hself] at h1 h2
  unfold gap at h
  rw [sub_div] at h
  intro i p
  change G.expectedPayoff (deviate μ i p) i ≤ G.expectedPayoff μ i + ε
  cases i with
  | row => linarith [hrow p]
  | col => linarith [hcol p]

/-- Every finite zero-sum game has the library's fictitious play property: the empirical beliefs of
every fictitious play are eventually an `ε`-equilibrium, for every `ε > 0`. This restates
Robinson's theorem in the language of Monderer and Shapley, with an arbitrary first round. -/
theorem hasFictitiousPlayProperty :
    (matrixGame A).toStrategicGame.HasFictitiousPlayProperty := by
  intro s hs ε hε
  have h := tendsto_gap_of_step (isStep_of_isFictitiousPlay A s hs)
  filter_upwards [(tendsto_order.1 h).2 ε hε, eventually_gt_atTop 0] with t ht h0
  refine isApproxNash_of_gap_le A s ?_
  have h0 : (0 : ℝ) < t := by exact_mod_cast h0
  rw [div_lt_iff₀ h0] at ht
  rw [div_le_iff₀ (by positivity)]
  linarith

end FictitiousPlay

/-! ### Matching pennies: the theorem applied to the concrete example -/

/-- The two uniform strategies solve matching pennies. -/
theorem isSolution_pennies : IsSolution pennies .barycenter .barycenter := by
  simp only [IsSolution, iSup_fin_two, iInf_fin_two,
    GameTheoryLib.MathlibExtras.iConvexComb_eq_univ_sum, StdSimplex.weights_barycenter_apply]
  simp [pennies]

/-- The value of matching pennies is zero. -/
theorem value_pennies : value pennies = 0 := by
  rw [← isSolution_pennies.min_eq_value]
  simp only [iInf_fin_two, GameTheoryLib.MathlibExtras.iConvexComb_eq_univ_sum,
    StdSimplex.weights_barycenter_apply]
  simp [pennies]

/-- Robinson's theorem applied to the explicit simultaneous vector system. -/
theorem main_theorem_pennies :
    Tendsto (fun t : ℕ => (⨅ j, penniesU t j) / t) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ => (⨆ i, penniesV t i) / t) atTop (𝓝 0) :=
  value_pennies ▸ main_theorem isVectorSystem_pennies

/-- Robinson's theorem applied to the explicit alternating vector system. -/
theorem main_theorem_pennies_alternating :
    Tendsto (fun t : ℕ => (⨅ j, penniesAltU t j) / t) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ => (⨆ i, penniesAltV t i) / t) atTop (𝓝 0) :=
  value_pennies ▸ main_theorem isVectorSystem_penniesAlt

/-! ### The misprint in the last display of the paper -/

/-- A game with a dominant first row, which pays `1`. The second row pays `0`. -/
def dominated : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- Accumulated rows when the first row is always played. -/
def dominatedU (t : ℕ) : Fin 1 → ℝ := ![t]

/-- Accumulated columns: the single column is always played. -/
def dominatedV (t : ℕ) : Fin 2 → ℝ := ![t, 0]

/-- Always playing the dominant row is a vector system of both kinds. -/
theorem isVectorSystem_dominated (r : Rule) :
    IsVectorSystem r dominated dominatedU dominatedV where
  init := by simp [iSup_fin_two, dominatedU, dominatedV]
  step t := by
    refine ⟨0, 0, ?_, by simp, ?_, ?_⟩
    · simp [iSup_fin_two, dominatedV]
    · ext j; fin_cases j; simp [dominatedU, dominated, Matrix.row]
    · ext i; fin_cases i <;> simp [dominatedV, dominated, Matrix.col]

/-- The dominant row gives value one. -/
theorem value_dominated : value dominated = 1 := by
  refine tendsto_nhds_unique (main_theorem (isVectorSystem_dominated .simultaneous)).2 ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp [iSup_fin_two, dominatedV, ht]

/-- The last display of the paper prints `min V(t) / t` where the theorem has `min U(t) / t`. As
printed it is false: here `min V(t) / t = 0` for all `t`, while the value is `1`.

Reference: Robinson, *An Iterative Method of Solving a Game* (1951), last display, p. 301. -/
theorem last_display_min_V_false (r : Rule) :
    IsVectorSystem r dominated dominatedU dominatedV ∧
      ¬ Tendsto (fun t : ℕ => (⨅ i, dominatedV t i) / t) atTop (𝓝 (value dominated)) := by
  refine ⟨isVectorSystem_dominated r, fun h => ?_⟩
  have h0 : Tendsto (fun t : ℕ => (⨅ i, dominatedV t i) / t) atTop (𝓝 0) := by
    simp [iInf_fin_two, dominatedV]
  have := tendsto_nhds_unique h h0
  rw [value_dominated] at this
  exact one_ne_zero this

end

end Rob51
