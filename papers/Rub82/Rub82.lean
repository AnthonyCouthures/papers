module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic

/-!
# Perfect equilibrium in a bargaining model

A formalization of Ariel Rubinstein, *Perfect Equilibrium in a Bargaining Model*,
Econometrica 50(1) (1982), 97–109.

Two players divide a pie of size one. They alternate offers, forever if need be, and
each rejected offer costs one period. Preferences are ordinal relations over
"agreement `s` in period `t`" and "no agreement ever".

The file has six parts.

1. The model: outcomes, preferences, strategies, play, and perfect equilibrium.
2. Small concrete instances, stated before any theorem.
3. Lemmas 1–4, Propositions 1–4, and the Theorem of the paper.
4. Conclusion 1 (fixed bargaining costs), Conclusion 2 (fixed discounting factors), and the
   example of delayed agreement.
5. Corrections: a counterexample to the Theorem when continuity (A-4) is read exactly as
   printed, and the missing bound `c₂ ≤ 1` in Conclusion 1.
6. The Theorem applied to concrete games.

Lemmas 1–2 and 3–4 are mirror images, so each pair is proved once for a generic player `i`.
Player 1 of the paper is `TwoPlayer.row` and player 2 is `TwoPlayer.col`.
The file `NOTES.md` lists every place where the formal statement differs from the paper.
-/

namespace Rub82

@[expose] public section

open GameTheoryLib Set Filter Topology unitInterval

/-! ## 1. The model -/

/-- The set `S = [0, 1]` of partitions. The number `s` is the portion of player 1.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §2. -/
abbrev S : Type := unitInterval

/-- The two players of the library: `row` is player 1 and `col` is player 2. -/
abbrev Player : Type := TwoPlayer

/-- The opponent of a player. -/
def other : Player → Player
  | .row => .col
  | .col => .row

@[simp] theorem other_row : other .row = .col := rfl
@[simp] theorem other_col : other .col = .row := rfl
@[simp] theorem other_other (i : Player) : other (other i) = i := by cases i <;> rfl

/-- The portion of player `i`, as a point of `[0, 1]`: `s` for player 1, `1 - s` for player 2.
The map is its own inverse, so it also turns a portion of `i` back into a partition. -/
def part : Player → S → S
  | .row, s => s
  | .col, s => σ s

/-- The portion `s_i` of the pie that player `i` receives in the partition `s`.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §2. -/
def share (i : Player) (s : S) : ℝ := part i s

/-- An outcome is an agreement `s` in period `t`, or perpetual disagreement `(0, ∞)`.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §2. -/
inductive Outcome where
  /-- The players agree on `s` in period `t`. -/
  | agree (s : S) (t : ℕ)
  /-- The players never agree. -/
  | disagree

/-- The same outcome, one period later. -/
def Outcome.delay : Outcome → Outcome
  | .agree s t => .agree s (t + 1)
  | .disagree => .disagree

/-- A weak preference relation: `R a b` says that `a` is at least as good as `b`. -/
abbrev Pref : Type := Outcome → Outcome → Prop

/-- Strict preference: `a` is at least as good as `b`, and `b` is not as good as `a`. -/
def Better (R : Pref) (a b : Outcome) : Prop := R a b ∧ ¬ R b a

/-- Indifference. -/
def Indiff (R : Pref) (a b : Outcome) : Prop := R a b ∧ R b a

/-- A plan for one player after every history of rejected offers. The same type serves
the player who starts and the player who responds first. Only the coordinates of the right
parity are ever read, so this is the paper's `F` or `G` with unused coordinates added.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §2. -/
structure Strategy where
  /-- The offer made after the listed offers have been rejected. -/
  propose : List S → S
  /-- The answer (`true` for "Y") to a current offer after the listed offers were rejected. -/
  accept : List S → S → Bool

/-- The strategy `f | s¹ … sᵀ` left once the offers in `h` have been rejected.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §3. -/
def Strategy.after (f : Strategy) (h : List S) : Strategy where
  propose h' := f.propose (h ++ h')
  accept h' s := f.accept (h ++ h') s

/-- Who makes offer number `n` (counted from zero) when `p` starts against `q`. -/
def mover (p q : Strategy) (n : ℕ) : Strategy := if Even n then p else q

/-- The first `n` offers when `p` starts against `q` and every offer is rejected. -/
def history (p q : Strategy) : ℕ → List S
  | 0 => []
  | n + 1 => history p q n ++ [(mover p q n).propose (history p q n)]

/-- Offer number `n`, counted from zero, along the play in which all earlier ones fail. -/
def offer (p q : Strategy) (n : ℕ) : S := (mover p q n).propose (history p q n)

/-- The opponent accepts offer number `n`. -/
def Accepted (p q : Strategy) (n : ℕ) : Prop :=
  (mover q p n).accept (history p q n) (offer p q n) = true

open Classical in
/-- The outcome `P(p, q)` when `p` belongs to the player who starts. The first accepted
offer is the agreement and its position, counted from one, is the period.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §2. -/
noncomputable def outcome (p q : Strategy) : Outcome :=
  if h : ∃ n, Accepted p q n then .agree (offer p q (Nat.find h)) (Nat.find h + 1)
  else .disagree

/-- Perfect equilibrium `(p, q)` when player `i` starts with `p` and the opponent uses `q`.
With `i` equal to player 1 the six fields are (P-4), (P-5), (P-6), (P-1), (P-2), (P-3).
In the fields about an answer, `h` lists the rejected offers and `s` is the current one.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §3, Definition. -/
structure IsPerfect (R : Player → Pref) (i : Player) (p q : Strategy) : Prop where
  /-- (P-4) When `i` has to propose, no other plan does better. -/
  propose_first : ∀ h : List S, Even h.length → ∀ p',
    ¬ Better (R i) (outcome p' (q.after h)) (outcome (p.after h) (q.after h))
  /-- (P-5) When `i` plans to accept, no plan after a rejection does better. -/
  accept_first : ∀ (h : List S) (s : S), Odd h.length → p.accept h s = true → ∀ p',
    ¬ Better (R i) (outcome p' (q.after (h ++ [s]))) (.agree s 0)
  /-- (P-6) When `i` plans to reject, what follows is at least as good as the offer. -/
  reject_first : ∀ (h : List S) (s : S), Odd h.length → p.accept h s = false →
    R i (outcome (p.after (h ++ [s])) (q.after (h ++ [s]))) (.agree s 0)
  /-- (P-1) When the opponent has to propose, no other plan does better. -/
  propose_second : ∀ h : List S, Odd h.length → ∀ q',
    ¬ Better (R (other i)) (outcome q' (p.after h)) (outcome (q.after h) (p.after h))
  /-- (P-2) When the opponent plans to accept, no plan after a rejection does better. -/
  accept_second : ∀ (h : List S) (s : S), Even h.length → q.accept h s = true → ∀ q',
    ¬ Better (R (other i)) (outcome q' (p.after (h ++ [s]))) (.agree s 0)
  /-- (P-3) When the opponent plans to reject, what follows is at least as good. -/
  reject_second : ∀ (h : List S) (s : S), Even h.length → q.accept h s = false →
    R (other i) (outcome (q.after (h ++ [s])) (p.after (h ++ [s]))) (.agree s 0)

/-- The perfect equilibrium partitions when player `i` starts: the set `A` of the paper
for player 1 and the set `B` for player 2.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §4. -/
def PEP (R : Player → Pref) (i : Player) : Set S :=
  {s | ∃ p q, IsPerfect R i p q ∧ ∃ t, outcome p q = .agree s t}

/-- The set `Δ`: `y` is the smallest number with `(x, 1) ≾₁ (y, 0)`, and `x` is the
largest number with `(y, 1) ≾₂ (x, 0)`.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §5. -/
def Delta (R : Player → Pref) : Set (S × S) :=
  {z | IsLeast {y | R .row (.agree y 0) (.agree z.1 1)} z.2 ∧
       IsGreatest {x | R .col (.agree x 0) (.agree z.2 1)} z.1}

/-- The projection `Δ₁`. -/
def Delta₁ (R : Player → Pref) : Set S := {x | ∃ y, (x, y) ∈ Delta R}

/-- The projection `Δ₂`. -/
def Delta₂ (R : Player → Pref) : Set S := {y | ∃ x, (x, y) ∈ Delta R}

/-! ### Assumptions on preferences -/

/-- Assumptions (A-1)–(A-5) read exactly as printed, for player `i`. In (A-4) only the
set of agreements at least as good as a fixed outcome is asked to be closed.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §2. -/
structure PrintedAxioms (i : Player) (R : Pref) : Prop where
  /-- The relation is complete (hence reflexive). -/
  total : ∀ a b, R a b ∨ R b a
  /-- The relation is transitive. -/
  trans : ∀ a b c, R a b → R b c → R a c
  /-- (A-1) Pie is desirable. -/
  pie : ∀ r s t, share i s < share i r → Better R (.agree r t) (.agree s t)
  /-- (A-2), first part: time is valuable. -/
  time : ∀ s t₁ t₂, 0 < share i s → t₁ < t₂ → Better R (.agree s t₁) (.agree s t₂)
  /-- (A-2), second part: a positive portion beats perpetual disagreement. -/
  disagree : ∀ s t, 0 < share i s → Better R (.agree s t) .disagree
  /-- (A-3) Stationarity. -/
  stationary : ∀ r s t₁ t₂,
    R (.agree r t₁) (.agree s (t₁ + 1)) ↔ R (.agree r t₂) (.agree s (t₂ + 1))
  /-- (A-4), first part: continuity. -/
  upper : ∀ (r : ℕ → S) (r₀ s : S) (t₁ t₂ : ℕ), Tendsto r atTop (𝓝 r₀) →
    (∀ n, R (.agree (r n) t₁) (.agree s t₂)) → R (.agree r₀ t₁) (.agree s t₂)
  /-- (A-4), second part: continuity against perpetual disagreement. -/
  upper_disagree : ∀ (r : ℕ → S) (r₀ : S) (t : ℕ), Tendsto r atTop (𝓝 r₀) →
    (∀ n, R (.agree (r n) t) .disagree) → R (.agree r₀ t) .disagree
  /-- (A-5) The larger the portion, the larger the compensation for one period of delay. -/
  compensation : ∀ r s r' s', Indiff R (.agree r 1) (.agree s 0) →
    Indiff R (.agree r' 1) (.agree s' 0) → share i s < share i s' →
    share i r - share i s ≤ share i r' - share i s'

/-- Assumptions (A-1)–(A-5) with (A-4) read as continuity in both directions. This is the
reading that the paper's proofs use.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §2. -/
structure Axioms (i : Player) (R : Pref) : Prop extends PrintedAxioms i R where
  /-- (A-4), the missing direction: the agreements that are no better than a fixed one
  also form a closed set. -/
  lower : ∀ (r : ℕ → S) (r₀ s : S) (t₁ t₂ : ℕ), Tendsto r atTop (𝓝 r₀) →
    (∀ n, R (.agree s t₂) (.agree (r n) t₁)) → R (.agree s t₂) (.agree r₀ t₁)

/-- The part of the assumptions that needs no continuity: a complete transitive relation,
more pie is better, delay never helps, and perpetual disagreement is worst. -/
structure TimePref (i : Player) (R : Pref) : Prop where
  /-- The relation is complete. -/
  total : ∀ a b, R a b ∨ R b a
  /-- The relation is transitive. -/
  trans : ∀ a b c, R a b → R b c → R a c
  /-- More pie is better. -/
  pie : ∀ r s t, share i s < share i r → Better R (.agree r t) (.agree s t)
  /-- Delay never helps. -/
  time : ∀ s t₁ t₂, t₁ ≤ t₂ → R (.agree s t₁) (.agree s t₂)
  /-- Every agreement is at least as good as perpetual disagreement. -/
  disagree : ∀ s t, R (.agree s t) .disagree
  /-- A positive portion is better than perpetual disagreement. -/
  disagree_lt : ∀ s t, 0 < share i s → Better R (.agree s t) .disagree

/-- The assumptions that the Theorem really uses. Compared with `Axioms`, delay may be
costless and stationarity (A-3) is dropped. Dropping (A-3) does not extend the result to
preferences over calendar time, because perfect equilibrium already restarts the clock after
every rejection. -/
structure WeakAxioms (i : Player) (R : Pref) : Prop extends TimePref i R where
  /-- Continuity, upper sets. -/
  upper : ∀ (r : ℕ → S) (r₀ s : S) (t₁ t₂ : ℕ), Tendsto r atTop (𝓝 r₀) →
    (∀ n, R (.agree (r n) t₁) (.agree s t₂)) → R (.agree r₀ t₁) (.agree s t₂)
  /-- Continuity, lower sets. -/
  lower : ∀ (r : ℕ → S) (r₀ s : S) (t₁ t₂ : ℕ), Tendsto r atTop (𝓝 r₀) →
    (∀ n, R (.agree s t₂) (.agree (r n) t₁)) → R (.agree s t₂) (.agree r₀ t₁)
  /-- (A-5). -/
  compensation : ∀ r s r' s', Indiff R (.agree r 1) (.agree s 0) →
    Indiff R (.agree r' 1) (.agree s' 0) → share i s < share i s' →
    share i r - share i s ≤ share i r' - share i s'

/-- Getting the whole pie now is strictly better than getting it next period. -/
def Impatient (i : Player) (R : Pref) : Prop :=
  ∀ s, 0 < share i s → Better R (.agree s 0) (.agree s 1)

/-- The full reading of stationarity: a comparison survives a common delay of one period.
The paper adopts this as notation right after listing (A-1)–(A-5). It is a separate
hypothesis here because the printed (A-3) only compares dates one period apart. -/
def ShiftInvariant (R : Pref) : Prop := ∀ a b, R a b → R a.delay b.delay

/-! ### The two families of preferences -/

/-- Family I, fixed bargaining cost `c`: agreements are ranked by `s_i - c t`. Perpetual
disagreement is worst. Its rank against a zero portion is left open.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §2, I. -/
structure IsFixedCost (i : Player) (c : ℝ) (R : Pref) : Prop where
  /-- The relation is complete. -/
  total : ∀ a b, R a b ∨ R b a
  /-- The relation is transitive. -/
  trans : ∀ a b c, R a b → R b c → R a c
  /-- Agreements are ranked by portion minus cost. -/
  agree_iff : ∀ s t₁ s' t₂,
    R (.agree s t₁) (.agree s' t₂) ↔ share i s' - c * t₂ ≤ share i s - c * t₁
  /-- Every agreement is at least as good as perpetual disagreement. -/
  disagree : ∀ s t, R (.agree s t) .disagree
  /-- A positive portion is better than perpetual disagreement. -/
  disagree_lt : ∀ s t, 0 < share i s → Better R (.agree s t) .disagree

/-- Family II, fixed discounting factor `δ`: agreements are ranked by `s_i δ^t`. As in the
paper, `δ = 0` stands for the lexicographic preference (earlier first, then larger).

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §2, II. -/
structure IsDiscounting (i : Player) (δ : ℝ) (R : Pref) : Prop where
  /-- The relation is complete. -/
  total : ∀ a b, R a b ∨ R b a
  /-- The relation is transitive. -/
  trans : ∀ a b c, R a b → R b c → R a c
  /-- For `δ ≠ 0`, agreements are ranked by discounted portion. -/
  agree_iff : δ ≠ 0 → ∀ s t₁ s' t₂,
    (R (.agree s t₁) (.agree s' t₂) ↔ share i s' * δ ^ t₂ ≤ share i s * δ ^ t₁)
  /-- For `δ = 0`, agreements are ranked lexicographically. -/
  agree_iff_zero : δ = 0 → ∀ s t₁ s' t₂,
    (R (.agree s t₁) (.agree s' t₂) ↔ t₁ < t₂ ∨ (t₁ = t₂ ∧ share i s' ≤ share i s))
  /-- Every agreement is at least as good as perpetual disagreement. -/
  disagree : ∀ s t, R (.agree s t) .disagree
  /-- A positive portion is better than perpetual disagreement. -/
  disagree_lt : ∀ s t, 0 < share i s → Better R (.agree s t) .disagree

/-! ### Link with the strategic games of the library -/

/-- An outcome seen by one player. The two players rank outcomes differently, so the common
payoff scale of a `StrategicGame` carries the player's name. -/
structure Ranked (R : Player → Pref) where
  /-- The player who judges the outcome. -/
  player : Player
  /-- The outcome being judged. -/
  result : Outcome

/-- `a ≤ b` when the same player judges both and finds `b` at least as good. -/
instance (R : Player → Pref) : LE (Ranked R) where
  le a b := a.player = b.player ∧ R a.player b.result a.result

/-- The outcome when player `i` starts, player 1 uses `f`, and player 2 uses `g`. -/
noncomputable def play : Player → Strategy → Strategy → Outcome
  | .row, f, g => outcome f g
  | .col, f, g => outcome g f

/-- The bargaining game with starter `i` as a two-player game of the library. -/
noncomputable def bargainingGame (R : Player → Pref) (i : Player) :
    TwoPlayerGame Strategy Strategy (Ranked R) where
  payoff₁ f g := ⟨.row, play i f g⟩
  payoff₂ f g := ⟨.col, play i f g⟩

/-- Who proposes after the offers in `h` were rejected, when player 1 started. -/
def turn (h : List S) : Player := if Even h.length then .row else .col

/-! ## 2. Concrete instances -/

/-- Utility for a fixed bargaining cost, with perpetual disagreement at the bottom. -/
noncomputable def costUtility (i : Player) (c : ℝ) : Outcome → WithBot ℝ
  | .agree s t => ((share i s - c * t : ℝ) : WithBot ℝ)
  | .disagree => ⊥

/-- The preference with fixed bargaining cost `c`. -/
def costPref (i : Player) (c : ℝ) : Pref := fun a b => costUtility i c b ≤ costUtility i c a

/-- Utility for a discounting factor, with perpetual disagreement worth zero. -/
noncomputable def discountUtility (i : Player) (δ : ℝ) : Outcome → ℝ
  | .agree s t => share i s * δ ^ t
  | .disagree => 0

/-- The preference with discounting factor `δ > 0`. -/
def discountPref (i : Player) (δ : ℝ) : Pref :=
  fun a b => discountUtility i δ b ≤ discountUtility i δ a

theorem share_row (s : S) : share .row s = s := rfl
theorem share_col (s : S) : share .col s = 1 - s := by simp [share, part]

theorem share_nonneg (i : Player) (s : S) : 0 ≤ share i s := (part i s).2.1
theorem share_le_one (i : Player) (s : S) : share i s ≤ 1 := (part i s).2.2

/-- The cost utility is an instance of family I. -/
theorem costPref_isFixedCost (i : Player) (c : ℝ) : IsFixedCost i c (costPref i c) where
  total _ _ := le_total _ _
  trans _ _ _ h₁ h₂ := le_trans h₂ h₁
  agree_iff _ _ _ _ := WithBot.coe_le_coe
  disagree _ _ := bot_le
  disagree_lt _ _ _ := ⟨bot_le, not_le.2 (WithBot.bot_lt_coe _)⟩

/-- The discounted utility is an instance of family II when `δ > 0`. -/
theorem discountPref_isDiscounting (i : Player) {δ : ℝ} (hδ : 0 < δ) :
    IsDiscounting i δ (discountPref i δ) where
  total _ _ := le_total _ _
  trans _ _ _ h₁ h₂ := le_trans h₂ h₁
  agree_iff _ _ _ _ _ := Iff.rfl
  agree_iff_zero h := absurd h hδ.ne'
  disagree s t := mul_nonneg (share_nonneg i s) (pow_nonneg hδ.le t)
  disagree_lt s t hs :=
    ⟨mul_nonneg (share_nonneg i s) (pow_nonneg hδ.le t), not_le.2 (mul_pos hs (pow_pos hδ t))⟩

/-- The lexicographic preference (`δ = 0`) exists too: it is a bargaining cost of 2. -/
theorem costPref_two_isDiscounting_zero (i : Player) :
    IsDiscounting i 0 (costPref i 2) where
  total := (costPref_isFixedCost i 2).total
  trans := (costPref_isFixedCost i 2).trans
  agree_iff h := absurd rfl h
  agree_iff_zero _ s t₁ s' t₂ := by
    rw [(costPref_isFixedCost i 2).agree_iff]
    have h₀ := share_nonneg i s
    have h₁ := share_le_one i s
    have h₀' := share_nonneg i s'
    have h₁' := share_le_one i s'
    rcases lt_trichotomy t₁ t₂ with h | h | h
    · have : (t₁ : ℝ) + 1 ≤ t₂ := by exact_mod_cast h
      exact ⟨fun _ => .inl h, fun _ => by linarith⟩
    · subst h
      simp
    · have : (t₂ : ℝ) + 1 ≤ t₁ := by exact_mod_cast h
      refine ⟨fun h' => ?_, fun h' => by omega⟩
      exfalso; linarith
  disagree := (costPref_isFixedCost i 2).disagree
  disagree_lt := (costPref_isFixedCost i 2).disagree_lt

/-- A strategy that ignores history: always propose `x`, and accept `s` exactly when it
gives player `i` at least as much as `y` does. -/
noncomputable def stationary (i : Player) (x y : S) : Strategy where
  propose _ := x
  accept _ s := decide (share i y ≤ share i s)

/-- Sanity check: with discounting factors 1/2 the pair `(2/3, 1/3)` lies in `Δ`. -/
example : ((⟨2 / 3, by norm_num, by norm_num⟩, ⟨1 / 3, by norm_num, by norm_num⟩) : S × S) ∈
    Delta fun i => discountPref i (1 / 2) := by
  constructor <;> constructor <;>
    simp [discountPref, discountUtility, share_row, share_col, mem_lowerBounds, mem_upperBounds,
      ← Subtype.coe_le_coe]
  all_goals intros; linarith

/-! ## 3. The Theorem -/

/-! ### Portions -/

theorem part_part (i : Player) (s : S) : part i (part i s) = s := by
  cases i <;> simp [part]

theorem part_other (i : Player) (s : S) : part (other i) s = σ (part i s) := by
  cases i <;> simp [part]

theorem share_part (i : Player) (u : S) : share i (part i u) = u := by
  simp [share, part_part]

theorem share_other (i : Player) (s : S) : share (other i) s = 1 - share i s := by
  simp [share, part_other]

theorem share_injective (i : Player) {r s : S} (h : share i r = share i s) : r = s := by
  rw [← part_part i r, ← part_part i s, Subtype.ext h]

theorem continuous_part (i : Player) : Continuous (part i) := by
  cases i
  · exact continuous_id
  · exact unitInterval.continuous_symm

theorem continuous_share (i : Player) : Continuous (share i) :=
  continuous_subtype_val.comp (continuous_part i)

/-! ### Play, one offer at a time -/

@[simp] theorem Strategy.after_nil (f : Strategy) : f.after [] = f := rfl

theorem Strategy.after_after (f : Strategy) (h h' : List S) :
    (f.after h).after h' = f.after (h ++ h') := by
  simp [Strategy.after, List.append_assoc]

theorem mover_zero (p q : Strategy) : mover p q 0 = p := by simp [mover]

theorem mover_succ (p q : Strategy) (n : ℕ) : mover p q (n + 1) = mover q p n := by
  by_cases h : Even n <;> simp [mover, Nat.even_add_one, h]

theorem mover_after (p q : Strategy) (h : List S) (n : ℕ) :
    mover (p.after h) (q.after h) n = (mover p q n).after h := by
  by_cases hn : Even n <;> simp [mover, hn]

theorem history_succ (p q : Strategy) (n : ℕ) :
    history p q (n + 1) = p.propose [] ::
      history (q.after [p.propose []]) (p.after [p.propose []]) n := by
  induction n with
  | zero => simp [history, mover_zero]
  | succ n ih =>
    rw [history, ih, mover_succ, history, mover_after]
    rfl

theorem offer_succ (p q : Strategy) (n : ℕ) :
    offer p q (n + 1) = offer (q.after [p.propose []]) (p.after [p.propose []]) n := by
  rw [offer, offer, history_succ, mover_succ, mover_after]
  rfl

theorem accepted_succ (p q : Strategy) (n : ℕ) :
    Accepted p q (n + 1) ↔ Accepted (q.after [p.propose []]) (p.after [p.propose []]) n := by
  rw [Accepted, Accepted, offer_succ, history_succ, mover_succ, mover_after]
  rfl

theorem accepted_zero (p q : Strategy) :
    Accepted p q 0 ↔ q.accept [] (p.propose []) = true := by
  simp [Accepted, mover_zero, history, offer]

/-- If the first offer is accepted, the play ends in period 1. -/
theorem outcome_of_accept {p q : Strategy} (h : q.accept [] (p.propose []) = true) :
    outcome p q = .agree (p.propose []) 1 := by
  classical
  have h0 := (accepted_zero p q).2 h
  have hex : ∃ n, Accepted p q n := ⟨0, h0⟩
  have hf : Nat.find hex = 0 := (Nat.find_eq_zero hex).2 h0
  simp only [outcome, hex, ↓reduceDIte]
  rw [Outcome.agree.injEq]
  refine ⟨?_, by simpa using hf⟩
  have : offer p q 0 = p.propose [] := by simp [offer, mover_zero, history]
  rw [← this]
  congr 1

/-- If the first offer is rejected, the roles are exchanged and one period is lost. -/
theorem outcome_of_reject {p q : Strategy} (h : q.accept [] (p.propose []) = false) :
    outcome p q =
      (outcome (q.after [p.propose []]) (p.after [p.propose []])).delay := by
  classical
  have h0 : ¬ Accepted p q 0 := by simp [accepted_zero, h]
  by_cases hex : ∃ n, Accepted (q.after [p.propose []]) (p.after [p.propose []]) n
  · have hex' : ∃ n, Accepted p q (n + 1) := by simpa only [accepted_succ] using hex
    have hex₀ : ∃ n, Accepted p q n := hex'.imp' (· + 1) fun _ h => h
    have hf : Nat.find hex₀ = Nat.find hex + 1 := by
      rw [Nat.find_comp_succ hex₀ hex' h0]
      congr 1
      exact Nat.find_congr' (by simp [accepted_succ])
    simp only [outcome, hex, hex₀, ↓reduceDIte, Outcome.delay]
    rw [Outcome.agree.injEq, ← offer_succ]
    constructor
    · congr 1
    · congr 1
  · have hex₀ : ¬ ∃ n, Accepted p q n := by
      rintro ⟨n, hn⟩
      cases n with
      | zero => exact h0 hn
      | succ n => exact hex ⟨n, (accepted_succ p q n).1 hn⟩
    simp only [outcome, hex, hex₀, ↓reduceDIte, Outcome.delay]

/-- Agreements are accepted offers, and the first period is period 1. -/
theorem exists_of_outcome_eq {p q : Strategy} {s : S} {t : ℕ} (h : outcome p q = .agree s t) :
    ∃ n, t = n + 1 ∧ s = offer p q n ∧ Accepted p q n := by
  classical
  unfold outcome at h
  split at h
  · next hex =>
    rw [Outcome.agree.injEq] at h
    exact ⟨_, h.2.symm, h.1.symm, Nat.find_spec hex⟩
  · cases h

theorem one_le_of_outcome_eq {p q : Strategy} {s : S} {t : ℕ}
    (h : outcome p q = .agree s t) : 1 ≤ t := by
  obtain ⟨n, rfl, -⟩ := exists_of_outcome_eq h
  omega

/-- A play that goes on after a rejection reaches agreement one period later than the
continuation does. -/
theorem outcome_after_eq {p q : Strategy} {s : S} {t : ℕ}
    (hq : q.accept [] (p.propose []) = false) (h : outcome p q = .agree s t) :
    ∃ t', t = t' + 1 ∧
      outcome (q.after [p.propose []]) (p.after [p.propose []]) = .agree s t' := by
  rw [outcome_of_reject hq] at h
  cases ho : outcome (q.after [p.propose []]) (p.after [p.propose []]) with
  | disagree => rw [ho] at h; cases h
  | agree r t' =>
    rw [ho, Outcome.delay, Outcome.agree.injEq] at h
    exact ⟨t', h.2.symm, by rw [h.1]⟩

/-! ### Perfect equilibrium passes to subgames -/

/-- After one rejected offer, the residual strategies form a perfect equilibrium of the
game in which the other player starts. -/
theorem IsPerfect.after_one {R : Player → Pref} {i : Player} {p q : Strategy}
    (h : IsPerfect R i p q) (s : S) :
    IsPerfect R (other i) (q.after [s]) (p.after [s]) where
  propose_first k hk p' := by
    simpa [Strategy.after_after] using
      h.propose_second (s :: k) (by simpa using hk.add_one) p'
  accept_first k r hk ha p' := by
    simpa [Strategy.after_after] using
      h.accept_second (s :: k) r (by simpa using hk.add_one) ha p'
  reject_first k r hk ha := by
    simpa [Strategy.after_after] using
      h.reject_second (s :: k) r (by simpa using hk.add_one) ha
  propose_second k hk p' := by
    simpa [Strategy.after_after] using
      h.propose_first (s :: k) (by simpa using hk.add_one) p'
  accept_second k r hk ha p' := by
    simpa [Strategy.after_after] using
      h.accept_first (s :: k) r (by simpa using hk.add_one) ha p'
  reject_second k r hk ha := by
    simpa [Strategy.after_after] using
      h.reject_first (s :: k) r (by simpa using hk.add_one) ha

/-! ### Consequences of the assumptions on one preference -/

theorem not_better {R : Pref} (total : ∀ a b, R a b ∨ R b a) {a b : Outcome} :
    ¬ Better R a b ↔ R b a := by
  unfold Better
  constructor
  · intro h
    by_contra hb
    exact h ⟨(total a b).resolve_right hb, hb⟩
  · exact fun h h' => h'.2 h

/-- A closed set of partitions that contains every partition with a positive portion for
`i` contains every partition. -/
theorem mem_of_isClosed {i : Player} {C : Set S} (hC : IsClosed C)
    (h : ∀ s, 0 < share i s → s ∈ C) (s : S) : s ∈ C := by
  rcases (share_nonneg i s).lt_or_eq with hs | hs
  · exact h s hs
  have hcl : IsClosed (part i ⁻¹' C) := hC.preimage (continuous_part i)
  have hsub : Ioi (0 : S) ⊆ part i ⁻¹' C := fun u hu => h _ (by rw [share_part]; exact hu)
  have hmem : (0 : S) ∈ closure (Ioi (0 : S)) := by
    rw [closure_Ioi' ⟨1, by simp⟩]; exact self_mem_Ici
  have h0 := closure_minimal hsub hcl hmem
  have : s = part i 0 := share_injective i (by rw [share_part, ← hs]; rfl)
  rw [this]
  exact h0

theorem isClosed_of_seq {P : S → Prop}
    (h : ∀ (r : ℕ → S) (r₀ : S), Tendsto r atTop (𝓝 r₀) → (∀ n, P (r n)) → P r₀) :
    IsClosed {r | P r} :=
  IsSeqClosed.isClosed fun r r₀ hr hlim => h r r₀ hlim hr

/-- The printed assumptions imply the continuity-free ones. Continuity is needed for a
player whose portion is zero, about whom (A-2) is silent. -/
theorem PrintedAxioms.timePref {i : Player} {R : Pref} (h : PrintedAxioms i R) :
    TimePref i R where
  total := h.total
  trans := h.trans
  pie := h.pie
  time s t₁ t₂ ht := by
    rcases ht.eq_or_lt with rfl | ht
    · exact (h.total _ _).elim id id
    have hC : IsClosed {r | R (.agree r t₁) (.agree s t₂)} :=
      isClosed_of_seq fun r r₀ hlim hr => h.upper r r₀ s t₁ t₂ hlim hr
    rcases (share_nonneg i s).lt_or_eq with hs | hs
    · exact (h.time s t₁ t₂ hs ht).1
    refine mem_of_isClosed (i := i) hC (fun r hr => ?_) s
    exact h.trans _ _ _ (h.time r t₁ t₂ hr ht).1 (h.pie r s t₂ (hs ▸ hr)).1
  disagree s t := by
    have hC : IsClosed {r | R (.agree r t) .disagree} :=
      isClosed_of_seq fun r r₀ hlim hr => h.upper_disagree r r₀ t hlim hr
    exact mem_of_isClosed (i := i) hC (fun r hr => (h.disagree r t hr).1) s
  disagree_lt := h.disagree

theorem Axioms.weak {i : Player} {R : Pref} (h : Axioms i R) : WeakAxioms i R where
  toTimePref := h.toPrintedAxioms.timePref
  upper := h.upper
  lower := h.lower
  compensation := h.compensation

theorem PrintedAxioms.impatient {i : Player} {R : Pref} (h : PrintedAxioms i R) :
    Impatient i R := fun s hs => h.time s 0 1 hs one_pos

namespace TimePref

variable {i : Player} {R : Pref} (h : TimePref i R)
include h

theorem refl (a : Outcome) : R a a := (h.total a a).elim id id

theorem agree_iff (r s : S) (t : ℕ) :
    R (.agree r t) (.agree s t) ↔ share i s ≤ share i r := by
  constructor
  · intro hR
    by_contra hlt
    exact (h.pie s r t (not_le.1 hlt)).2 hR
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · exact (h.pie r s t hlt).1
    · rw [share_injective i heq]; exact h.refl _

/-- A larger portion at an earlier date is at least as good. -/
theorem agree_of_le {r s : S} {t₁ t₂ : ℕ} (hs : share i s ≤ share i r) (ht : t₁ ≤ t₂) :
    R (.agree r t₁) (.agree s t₂) :=
  h.trans _ _ _ ((h.agree_iff r s t₁).2 hs) (h.time s t₁ t₂ ht)

theorem better_of_better_of_le {a b c : Outcome} (h₁ : Better R a b) (h₂ : R b c) :
    Better R a c :=
  ⟨h.trans _ _ _ h₁.1 h₂, fun hca => h₁.2 (h.trans _ _ _ h₂ hca)⟩

end TimePref

/-! ### Agreement is reached -/

/-- A perfect equilibrium never leads to perpetual disagreement when the responder is
impatient. The paper uses this fact without stating it. -/
theorem IsPerfect.outcome_ne_disagree_of_responder {R : Player → Pref} {i : Player}
    {p q : Strategy} (hi : TimePref i (R i)) (hj : WeakAxioms (other i) (R (other i)))
    (hjI : Impatient (other i) (R (other i))) (h : IsPerfect R i p q) :
    outcome p q ≠ .disagree := by
  intro hd
  -- every offer that leaves something to `i` is rejected, so the responder can wait for it
  have key : ∀ s, 0 < share i s → 0 < share (other i) s →
      R (other i) (.agree (part (other i) 1) 1) (.agree s 0) := by
    intro s hs hs'
    let p' : Strategy := ⟨fun _ => s, p.accept⟩
    have hrej : q.accept [] s = false := by
      by_contra hacc
      have hacc : q.accept [] s = true := by simpa using hacc
      have := h.propose_first [] (by simp) p'
      rw [Strategy.after_nil, Strategy.after_nil, hd,
        outcome_of_accept (p := p') hacc] at this
      exact this (hi.disagree_lt s 1 hs)
    have h3 := h.reject_second [] s (by simp) hrej
    cases ho : outcome (q.after ([] ++ [s])) (p.after ([] ++ [s])) with
    | disagree =>
      rw [ho] at h3
      exact absurd h3 (hj.disagree_lt s 0 hs').2
    | agree c t =>
      rw [ho] at h3
      refine hj.trans _ _ _ (hj.agree_of_le ?_ (one_le_of_outcome_eq ho)) h3
      rw [share_part]
      exact share_le_one _ _
  have hC : IsClosed {s | R (other i) (.agree (part (other i) 1) 1) (.agree s 0)} :=
    isClosed_of_seq fun r r₀ hlim hr => hj.lower r r₀ _ 0 1 hlim hr
  have hall : ∀ s, 0 < share i s →
      R (other i) (.agree (part (other i) 1) 1) (.agree s 0) := by
    intro s hs
    rcases (share_nonneg (other i) s).lt_or_eq with hs' | hs'
    · exact key s hs hs'
    · -- the responder gets nothing in `s`, so compare with an equal split
      let m : S := part (other i) ⟨1 / 2, by norm_num, by norm_num⟩
      have hm : share (other i) m = 1 / 2 := share_part _ _
      have hm' : share i m = 1 / 2 := by
        have := share_other (other i) m
        rw [other_other, hm] at this
        rw [this]; norm_num
      refine hj.trans _ _ _ (key m (by rw [hm']; norm_num) (by rw [hm]; norm_num))
        ((hj.agree_iff _ _ _).2 ?_)
      rw [← hs', hm]; norm_num
  have h1 := mem_of_isClosed (i := i) hC hall (part (other i) 1)
  exact (hjI (part (other i) 1) (by rw [share_part]; norm_num)).2 h1

/-- If both players satisfy the assumptions and at least one of them is impatient, every
perfect equilibrium ends in agreement. -/
theorem IsPerfect.exists_agree {R : Player → Pref} (hR : ∀ i, WeakAxioms i (R i))
    {k : Player} (hk : Impatient k (R k)) {i : Player} {p q : Strategy}
    (h : IsPerfect R i p q) : ∃ s t, outcome p q = .agree s t ∧ 1 ≤ t := by
  have main : outcome p q ≠ .disagree := by
    by_cases hki : k = other i
    · subst hki
      exact h.outcome_ne_disagree_of_responder (hR i).toTimePref (hR _) hk
    · have hki : k = i := by cases k <;> cases i <;> simp_all
      subst hki
      intro hd
      cases hacc : q.accept [] (p.propose []) with
      | true => rw [outcome_of_accept hacc] at hd; cases hd
      | false =>
        have hsub := h.after_one (p.propose [])
        have hne := hsub.outcome_ne_disagree_of_responder (hR _).toTimePref
          (by simpa using hR k) (by simpa using hk)
        rw [outcome_of_reject hacc] at hd
        cases ho : outcome (q.after [p.propose []]) (p.after [p.propose []]) with
        | disagree => exact hne ho
        | agree s t => rw [ho] at hd; cases hd
  cases ho : outcome p q with
  | disagree => exact absurd ho main
  | agree s t => exact ⟨s, t, rfl, one_le_of_outcome_eq ho⟩

/-! ### Lemmas 1–4 -/

/-- Lemmas 1 and 2 together. Let `a` be a perfect equilibrium partition when `i` starts.
Every `b` that `i` prefers is countered by a perfect equilibrium partition `c` of the game
in which the opponent starts, with `(c, 1)` at least as good as `(b, 0)` for the opponent. -/
theorem exists_counter_of_better {R : Player → Pref} (hR : ∀ i, WeakAxioms i (R i))
    {k : Player} (hk : Impatient k (R k)) {i : Player} {a b : S} (ha : a ∈ PEP R i)
    (hab : share i a < share i b) :
    ∃ c ∈ PEP R (other i), R (other i) (.agree c 1) (.agree b 0) := by
  obtain ⟨p, q, h, t, ht⟩ := ha
  have hrej : q.accept [] b = false := by
    by_contra hacc
    have hacc : q.accept [] b = true := by simpa using hacc
    let p' : Strategy := ⟨fun _ => b, p.accept⟩
    have := h.propose_first [] (by simp) p'
    rw [Strategy.after_nil, Strategy.after_nil, ht, outcome_of_accept (p := p') hacc] at this
    exact this ((hR i).better_of_better_of_le ((hR i).pie b a 1 hab)
      ((hR i).time a 1 t (one_le_of_outcome_eq ht)))
  have h3 := h.reject_second [] b (by simp) hrej
  have hsub := h.after_one b
  obtain ⟨c, t', hc, ht'⟩ := hsub.exists_agree hR hk
  rw [List.nil_append, hc] at h3
  exact ⟨c, ⟨_, _, hsub, t', hc⟩, (hR _).trans _ _ _ ((hR _).time c 1 t' ht') h3⟩

/-- Lemmas 3 and 4 together. Let `a` be a perfect equilibrium partition when `i` starts.
If the opponent prefers `(b, 1)` to `(a, 0)`, some perfect equilibrium partition `c` of the
same game makes `(c, 1)` at least as good as `(b, 0)` for `i`. -/
theorem exists_threat_of_better {R : Player → Pref} (hR : ∀ i, WeakAxioms i (R i))
    {k : Player} (hk : Impatient k (R k)) {i : Player} {a b : S} (ha : a ∈ PEP R i)
    (hab : Better (R (other i)) (.agree b 1) (.agree a 0)) :
    ∃ c ∈ PEP R i, R i (.agree c 1) (.agree b 0) := by
  obtain ⟨p, q, h, t, ht⟩ := ha
  cases hacc : q.accept [] (p.propose []) with
  | false =>
    -- Case A: the first offer is rejected, so `a` is also an outcome when the other starts
    obtain ⟨t', -, hc⟩ := outcome_after_eq hacc ht
    have ha' : a ∈ PEP R (other i) := ⟨_, _, h.after_one _, t', hc⟩
    have hlt : share (other i) a < share (other i) b := by
      by_contra hle
      exact hab.2 ((hR _).agree_of_le (not_lt.1 hle) zero_le_one)
    simpa using exists_counter_of_better hR hk ha' hlt
  | true =>
    -- Case B: the first offer is `a` and it is accepted
    have hpa : p.propose [] = a := by
      rw [outcome_of_accept hacc, Outcome.agree.injEq] at ht
      exact ht.1
    rw [hpa] at hacc
    have hrej : p.accept [a] b = false := by
      by_contra hb
      have hb : p.accept [a] b = true := by simpa using hb
      let q' : Strategy := ⟨fun _ => b, q.accept⟩
      have := h.accept_second [] a (by simp) hacc q'
      rw [List.nil_append,
        outcome_of_accept (p := q') (q := p.after [a]) (by simpa [Strategy.after] using hb)]
        at this
      exact this hab
    have h6 := h.reject_first [a] b (by simp) hrej
    have hsub : IsPerfect R i (p.after ([a] ++ [b])) (q.after ([a] ++ [b])) := by
      simpa [Strategy.after_after] using (h.after_one a).after_one b
    obtain ⟨c, t', hc, ht'⟩ := hsub.exists_agree hR hk
    rw [hc] at h6
    exact ⟨c, ⟨_, _, hsub, t', hc⟩, (hR _).trans _ _ _ ((hR _).time c 1 t' ht') h6⟩

/-- **Lemma 1.** For `a ∈ A` and `b > a` there is `c ∈ B` with `(c, 1) ≿₂ (b, 0)`.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Lemma 1. -/
theorem lemma1 {R : Player → Pref} (hR : ∀ i, Axioms i (R i)) {a b : S}
    (ha : a ∈ PEP R .row) (hab : a < b) :
    ∃ c ∈ PEP R .col, R .col (.agree c 1) (.agree b 0) :=
  exists_counter_of_better (fun i => (hR i).weak) (hR .row).impatient ha hab

/-- **Lemma 2.** For `a ∈ B` and `b < a` there is `c ∈ A` with `(c, 1) ≿₁ (b, 0)`.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Lemma 2. -/
theorem lemma2 {R : Player → Pref} (hR : ∀ i, Axioms i (R i)) {a b : S}
    (ha : a ∈ PEP R .col) (hab : b < a) :
    ∃ c ∈ PEP R .row, R .row (.agree c 1) (.agree b 0) :=
  exists_counter_of_better (fun i => (hR i).weak) (hR .row).impatient ha
    (by simpa [share_col] using hab)

/-- **Lemma 3.** For `a ∈ A` and `(b, 1) ≻₂ (a, 0)` there is `c ∈ A` with
`(c, 1) ≿₁ (b, 0)`.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Lemma 3. -/
theorem lemma3 {R : Player → Pref} (hR : ∀ i, Axioms i (R i)) {a b : S}
    (ha : a ∈ PEP R .row) (hab : Better (R .col) (.agree b 1) (.agree a 0)) :
    ∃ c ∈ PEP R .row, R .row (.agree c 1) (.agree b 0) :=
  exists_threat_of_better (fun i => (hR i).weak) (hR .row).impatient ha hab

/-- **Lemma 4.** For `a ∈ B` and `(b, 1) ≻₁ (a, 0)` there is `c ∈ B` with
`(c, 1) ≿₂ (b, 0)`.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Lemma 4. -/
theorem lemma4 {R : Player → Pref} (hR : ∀ i, Axioms i (R i)) {a b : S}
    (ha : a ∈ PEP R .col) (hab : Better (R .row) (.agree b 1) (.agree a 0)) :
    ∃ c ∈ PEP R .col, R .col (.agree c 1) (.agree b 0) :=
  exists_threat_of_better (fun i => (hR i).weak) (hR .row).impatient ha hab

/-- If no partition is an equilibrium partition for both orders of play, then a perfect
equilibrium that reaches agreement does so in the first period. Agreement itself is
`IsPerfect.exists_agree`.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §6, Remark. -/
theorem immediate_agreement {R : Player → Pref} {i : Player}
    (hd : Disjoint (PEP R i) (PEP R (other i))) {p q : Strategy} (h : IsPerfect R i p q)
    {s : S} {t : ℕ} (ht : outcome p q = .agree s t) : t = 1 := by
  cases hacc : q.accept [] (p.propose []) with
  | true => rw [outcome_of_accept hacc, Outcome.agree.injEq] at ht; exact ht.2.symm
  | false =>
    obtain ⟨t', -, hc⟩ := outcome_after_eq hacc ht
    exact (disjoint_left.1 hd ⟨p, q, h, t, ht⟩ ⟨_, _, h.after_one _, t', hc⟩).elim

/-! ### Stationary strategies and Proposition 1 -/

theorem stationary_after (i : Player) (x y : S) (h : List S) :
    (stationary i x y).after h = stationary i x y := rfl

/-- Against an opponent who always proposes `y` and accepts only what leaves `i` at most
`x`, player `i` never gets more than `x` and never before period 1. This holds whoever
starts. -/
theorem le_of_stationary {i : Player} {R : Pref} (h : TimePref i R) {x y : S}
    (hyx : share i y ≤ share i x) (p : Strategy) :
    R (.agree x 1) (outcome p (stationary (other i) y x)) ∧
    R (.agree x 1) (outcome (stationary (other i) y x) p) := by
  have acc : ∀ (l : List S) (s : S), (stationary (other i) y x).accept l s = true →
      share i s ≤ share i x := by
    intro l s hs
    have hs : share (other i) x ≤ share (other i) s := by simpa [stationary] using hs
    rw [share_other, share_other] at hs
    linarith
  constructor
  · cases ho : outcome p (stationary (other i) y x) with
    | disagree => exact h.disagree _ _
    | agree s t =>
      obtain ⟨n, rfl, rfl, hn⟩ := exists_of_outcome_eq ho
      refine h.agree_of_le ?_ (by omega)
      by_cases he : Even n
      · simp only [Accepted, mover, he, ite_true] at hn
        exact acc _ _ hn
      · simpa [offer, mover, he, stationary] using hyx
  · cases ho : outcome (stationary (other i) y x) p with
    | disagree => exact h.disagree _ _
    | agree s t =>
      obtain ⟨n, rfl, rfl, hn⟩ := exists_of_outcome_eq ho
      refine h.agree_of_le ?_ (by omega)
      by_cases he : Even n
      · simpa [offer, mover, he, stationary] using hyx
      · simp only [Accepted, mover, he, ite_false] at hn
        exact acc _ _ hn

/-- When player `i` has to offer `x` next period, `y` is the least favourable current offer
that `i` still accepts. -/
def Cutoff (i : Player) (R : Pref) (x y : S) : Prop :=
  ∀ s, R (.agree s 0) (.agree x 1) ↔ share i y ≤ share i s

theorem Cutoff.share_le {i : Player} {R : Pref} (h : TimePref i R) {x y : S}
    (hc : Cutoff i R x y) : share i y ≤ share i x :=
  (hc x).1 (h.time x 0 1 zero_le_one)

/-- The first offer of a stationary pair is accepted at once. -/
theorem outcome_stationary (i : Player) {x y x' : S}
    (hx : share (other i) x' ≤ share (other i) x) :
    outcome (stationary i x y) (stationary (other i) y x') = .agree x 1 :=
  outcome_of_accept (by simpa [stationary] using hx)

/-- The strategies in the proof of Proposition 1 form a perfect equilibrium. -/
theorem isPerfect_stationary {R : Player → Pref} (hR : ∀ i, TimePref i (R i)) {i : Player}
    {x y : S} (hi : Cutoff i (R i) x y) (hj : Cutoff (other i) (R (other i)) y x) :
    IsPerfect R i (stationary i x y) (stationary (other i) y x) := by
  -- the three conditions of one player, whoever starts
  have key : ∀ (k : Player) (x y : S), Cutoff k (R k) x y → ∀ p' : Strategy,
      R k (outcome (stationary k x y) (stationary (other k) y x))
        (outcome p' (stationary (other k) y x)) := by
    intro k x y hc p'
    rw [outcome_stationary k le_rfl]
    exact (le_of_stationary (hR k) (hc.share_le (hR k)) p').1
  have acc : ∀ (k : Player) (x y : S), Cutoff k (R k) x y → ∀ l s,
      (stationary k x y).accept l s = true → ∀ p' : Strategy,
      R k (.agree s 0) (outcome p' (stationary (other k) y x)) := by
    intro k x y hc l s hs p'
    exact (hR k).trans _ _ _ ((hc s).2 (by simpa [stationary] using hs))
      (le_of_stationary (hR k) (hc.share_le (hR k)) p').1
  have rej : ∀ (k : Player) (x y : S), Cutoff k (R k) x y → ∀ l s,
      (stationary k x y).accept l s = false →
      R k (outcome (stationary k x y) (stationary (other k) y x)) (.agree s 0) := by
    intro k x y hc l s hs
    rw [outcome_stationary k le_rfl]
    have : ¬ share k y ≤ share k s := by simpa [stationary] using hs
    exact ((hR k).total _ _).resolve_right fun h => this ((hc s).1 h)
  have key' := key (other i) y x hj
  have acc' := acc (other i) y x hj
  have rej' := rej (other i) y x hj
  simp only [other_other] at key' acc' rej'
  exact
    { propose_first := fun h _ p' => (not_better (hR i).total).2 (key i x y hi p')
      accept_first := fun h s _ hs p' =>
        (not_better (hR i).total).2 (acc i x y hi h s hs p')
      reject_first := fun h s _ hs => rej i x y hi h s hs
      propose_second := fun h _ q' => (not_better (hR _).total).2 (key' q')
      accept_second := fun h s _ hs q' => (not_better (hR _).total).2 (acc' h s hs q')
      reject_second := fun h s _ hs => rej' h s hs }

theorem mem_pep_of_cutoff {R : Player → Pref} (hR : ∀ i, TimePref i (R i)) {i : Player}
    {x y : S} (hi : Cutoff i (R i) x y) (hj : Cutoff (other i) (R (other i)) y x) :
    x ∈ PEP R i :=
  ⟨_, _, isPerfect_stationary hR hi hj, 1, outcome_stationary i le_rfl⟩

/-- `(x, y)` lies in `Δ` exactly when `y` is the cutoff of player 1 for `x` and `x` is the
cutoff of player 2 for `y`. -/
theorem mem_delta_iff {R : Player → Pref} (hR : ∀ i, TimePref i (R i)) {x y : S} :
    (x, y) ∈ Delta R ↔ Cutoff .row (R .row) x y ∧ Cutoff .col (R .col) y x := by
  unfold Delta Cutoff
  simp only [mem_ofPred_eq]
  refine and_congr ⟨fun h s => ⟨fun hs => h.2 hs, fun hs => ?_⟩, fun h => ⟨?_, ?_⟩⟩
    ⟨fun h s => ⟨fun hs => ?_, fun hs => ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · exact (hR .row).trans _ _ _ (((hR .row).agree_iff s y 0).2 hs) h.1
  · exact (h y).2 le_rfl
  · exact fun s hs => (h s).1 hs
  · have : (s : ℝ) ≤ x := h.2 hs
    rw [share_col, share_col]
    linarith
  · exact (hR .col).trans _ _ _ (((hR .col).agree_iff s x 0).2 hs) h.1
  · exact (h x).2 le_rfl
  · intro s hs
    have := (h s).1 hs
    rw [share_col, share_col] at this
    exact Subtype.coe_le_coe.1 (by linarith)

/-- **Proposition 1.** If `(x, y) ∈ Δ`, then `x ∈ A` and `y ∈ B`. The printed form of the
assumptions is enough here.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Proposition 1. -/
theorem proposition1 {R : Player → Pref} (hR : ∀ i, PrintedAxioms i (R i)) {x y : S}
    (h : (x, y) ∈ Delta R) : x ∈ PEP R .row ∧ y ∈ PEP R .col := by
  have hT := fun i => (hR i).timePref
  obtain ⟨h₁, h₂⟩ := (mem_delta_iff hT).1 h
  exact ⟨mem_pep_of_cutoff hT h₁ h₂, mem_pep_of_cutoff hT (i := .col) h₂ h₁⟩

/-! ### Nash equilibrium -/

/-- Nash equilibrium of the library, spelled out: neither player has a deviation that is
strictly better. -/
theorem isNash_iff {R : Player → Pref} (hR : ∀ i, TimePref i (R i)) (i : Player)
    (f g : Strategy) :
    (bargainingGame R i).toStrategicGame.IsNashEquilibrium ((bargainingGame R i).profile f g) ↔
      (∀ f', ¬ Better (R .row) (play i f' g) (play i f g)) ∧
      (∀ g', ¬ Better (R .col) (play i f g') (play i f g)) := by
  rw [TwoPlayerGame.isNashEquilibrium_iff]
  simp only [not_better (hR _).total]
  exact ⟨fun h => ⟨fun f' => (h.1 f').2, fun g' => (h.2 g').2⟩,
    fun h => ⟨fun f' => ⟨rfl, h.1 f'⟩, fun g' => ⟨rfl, h.2 g'⟩⟩⟩

/-- **Proposition** (§3). Every partition is induced by a Nash equilibrium, with agreement
in the first period.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §3,
Proposition. -/
theorem nash_proposition {R : Player → Pref} (hR : ∀ i, PrintedAxioms i (R i)) (s : S) :
    ∃ f g, (bargainingGame R .row).toStrategicGame.IsNashEquilibrium
      ((bargainingGame R .row).profile f g) ∧ outcome f g = .agree s 1 := by
  have hT := fun i => (hR i).timePref
  have ho := outcome_stationary .row (x := s) (y := s) le_rfl
  refine ⟨stationary .row s s, stationary .col s s, (isNash_iff hT _ _ _).2 ⟨?_, ?_⟩, ho⟩
  · intro f'
    rw [not_better (hT _).total]
    change R .row (outcome _ _) (outcome _ _)
    rw [show outcome (stationary .row s s) (stationary .col s s) = _ from ho]
    exact (le_of_stationary (hT .row) le_rfl f').1
  · intro g'
    rw [not_better (hT _).total]
    change R .col (outcome _ _) (outcome _ _)
    rw [show outcome (stationary .row s s) (stationary .col s s) = _ from ho]
    exact (le_of_stationary (hT .col) (y := s) (x := s) le_rfl g').2

/-- A perfect equilibrium is a Nash equilibrium, in the form used below. -/
theorem IsPerfect.nash {R : Player → Pref} (hR : ∀ i, TimePref i (R i))
    (hS : ∀ i, ShiftInvariant (R i)) {i : Player} {p q : Strategy} (h : IsPerfect R i p q) :
    (∀ p', R i (outcome p q) (outcome p' q)) ∧
    (∀ q', R (other i) (outcome p q) (outcome p q')) := by
  refine ⟨fun p' => (not_better (hR i).total).1 (h.propose_first [] (by simp) p'),
    fun q' => ?_⟩
  set s := p.propose [] with hs
  have h2 := h.accept_second [] s (by simp)
  have h3 := h.reject_second [] s (by simp)
  have h1 := h.propose_second [s] (by simp)
  simp only [List.nil_append, not_better (hR _).total] at h1 h2 h3
  cases ha : q.accept [] s <;> cases ha' : q'.accept [] s
  · rw [outcome_of_reject ha, outcome_of_reject ha']
    exact hS _ _ _ (h1 _)
  · rw [outcome_of_reject ha, outcome_of_accept ha']
    exact hS _ _ _ (h3 ha)
  · rw [outcome_of_accept ha, outcome_of_reject ha']
    exact hS _ _ _ (h2 ha _)
  · rw [outcome_of_accept ha, outcome_of_accept ha']
    exact (hR _).refl _

/-- The definition of perfect equilibrium does what Selten's notion asks: after every
sequence of rejected offers, the residual strategies are a Nash equilibrium of the library's
strategic game for that subgame. Besides the delayed-agreement example, which has fixed
costs, this is the only result that uses stationarity.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §3. -/
theorem IsPerfect.nash_subgame {R : Player → Pref} (hR : ∀ i, TimePref i (R i))
    (hS : ∀ i, ShiftInvariant (R i)) {f g : Strategy} (h : IsPerfect R .row f g)
    (l : List S) :
    (bargainingGame R (turn l)).toStrategicGame.IsNashEquilibrium
      ((bargainingGame R (turn l)).profile (f.after l) (g.after l)) := by
  rw [isNash_iff hR]
  simp only [not_better (hR _).total]
  have key : ∀ (l : List S), (Even l.length → IsPerfect R .row (f.after l) (g.after l)) ∧
      (¬ Even l.length → IsPerfect R .col (g.after l) (f.after l)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact ⟨fun _ => by simpa using h, fun h' => by simp at h'⟩
    | append_singleton l s ih =>
      simp only [List.length_append, List.length_singleton, Nat.even_add_one, not_not,
        ← Strategy.after_after]
      exact ⟨fun hl => (ih.2 hl).after_one s, fun hl => (ih.1 hl).after_one s⟩
  by_cases hl : Even l.length
  · have := ((key l).1 hl).nash hR hS
    simpa [turn, hl, play] using this
  · have := ((key l).2 hl).nash hR hS
    simpa [turn, hl, play, and_comm] using this

/-! ### The functions `d₁` and `d₂` (Proposition 2)

Both are treated at once, in portions: `e u` is the smallest portion today that player `i`
finds at least as good as the portion `u` tomorrow. In the paper's notation `e = d₁` for
player 1, and `1 - e (1 - y) = d₂ y` for player 2. -/

/-- The properties of `d₁` used in Propositions 2–4: it lies below the diagonal, it is
increasing, and so is the compensation `u - e u`. -/
structure IsCompensation (e : S → S) : Prop where
  /-- Waiting never helps. -/
  le_self : ∀ u, e u ≤ u
  /-- The map is increasing. -/
  mono : Monotone e
  /-- The compensation for one period of delay is increasing. -/
  gap : ∀ u v : S, u ≤ v → (u : ℝ) - e u ≤ v - e v

/-- Each player has a present-value function `e` as described above. This is the first half
of the proof of Proposition 2, and the only place where (A-4) and (A-5) are used. -/
theorem WeakAxioms.exists_compensation {i : Player} {R : Pref} (h : WeakAxioms i R) :
    ∃ e : S → S, IsCompensation e ∧
      ∀ u v, R (.agree (part i v) 0) (.agree (part i u) 1) ↔ e u ≤ v := by
  have cont : ∀ {P : S → Prop}, IsClosed {r | P r} → IsClosed {v | P (part i v)} :=
    fun hP => hP.preimage (continuous_part i)
  have up : ∀ s t₁ t₂, IsClosed {r | R (.agree r t₁) (.agree s t₂)} := fun s t₁ t₂ =>
    isClosed_of_seq fun r r₀ hlim hr => h.upper r r₀ s t₁ t₂ hlim hr
  have low : ∀ s t₁ t₂, IsClosed {r | R (.agree s t₂) (.agree r t₁)} := fun s t₁ t₂ =>
    isClosed_of_seq fun r r₀ hlim hr => h.lower r r₀ s t₁ t₂ hlim hr
  have ord : ∀ (u v : S) (t : ℕ),
      R (.agree (part i u) t) (.agree (part i v) t) ↔ v ≤ u := by
    intro u v t
    rw [h.agree_iff, share_part, share_part, Subtype.coe_le_coe]
  have ex : ∀ u : S, ∃ m, IsLeast {v | R (.agree (part i v) 0) (.agree (part i u) 1)} m :=
    fun u => (cont (up (part i u) 0 1)).isCompact.exists_isLeast ⟨u, h.time _ 0 1 zero_le_one⟩
  choose e he using ex
  have cut : ∀ u v, R (.agree (part i v) 0) (.agree (part i u) 1) ↔ e u ≤ v := fun u v =>
    ⟨fun hv => (he u).2 hv, fun hv => h.trans _ _ _ ((ord v (e u) 0).2 hv) (he u).1⟩
  have le_self : ∀ u, e u ≤ u := fun u => (cut u u).1 (h.time _ 0 1 zero_le_one)
  have mono : Monotone e := fun u v huv =>
    (cut u (e v)).1 (h.trans _ _ _ ((cut v (e v)).2 le_rfl) ((ord v u 1).2 huv))
  -- a positive present value is an exact indifference
  have ind : ∀ u, 0 < e u → R (.agree (part i u) 1) (.agree (part i (e u)) 0) := by
    intro u hu
    have hcl := cont (low (part i u) 0 1)
    have hsub : Iio (e u) ⊆ {v | R (.agree (part i u) 1) (.agree (part i v) 0)} :=
      fun v hv => (h.total _ _).resolve_right fun hr => (not_le.2 hv) ((cut u v).1 hr)
    have hmem : e u ∈ closure (Iio (e u)) :=
      (closure_Iio' (a := e u) ⟨0, hu⟩).symm ▸ self_mem_Iic
    exact closure_minimal hsub hcl hmem
  -- (A-5) for two exact indifferences
  have comp : ∀ u v : S, u ≤ v → R (.agree (part i u) 1) (.agree (part i (e u)) 0) →
      R (.agree (part i v) 1) (.agree (part i (e v)) 0) → (u : ℝ) - e u ≤ v - e v := by
    intro u v huv hu hv
    rcases huv.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hlt' : e u < e v := by
      refine lt_of_le_of_ne (mono huv) fun heq => ?_
      have : R (.agree (part i u) 1) (.agree (part i v) 1) :=
        h.trans _ _ _ hu (heq ▸ (cut v (e v)).2 le_rfl)
      exact absurd ((ord u v 1).1 this) (not_le.2 hlt)
    have := h.compensation (part i u) (part i (e u)) (part i v) (part i (e v))
      ⟨hu, (cut u (e u)).2 le_rfl⟩ ⟨hv, (cut v (e v)).2 le_rfl⟩
      (by rw [share_part, share_part]; exact hlt')
    simpa only [share_part] using this
  refine ⟨e, ⟨le_self, mono, fun u v huv => ?_⟩, cut⟩
  have huv' : (u : ℝ) ≤ v := huv
  by_cases hv0 : e v = 0
  · have hu0 : e u = 0 := le_antisymm (hv0 ▸ mono huv) bot_le
    rw [hu0, hv0]; simpa using huv
  have hv := ind v (lt_of_le_of_ne bot_le (Ne.symm hv0))
  by_cases hu : R (.agree (part i u) 1) (.agree (part i (e u)) 0)
  · exact comp u v huv hu hv
  -- `u` is worth less than nothing today, so pass through the portion worth exactly zero
  have hu0 : e u = 0 := by
    by_contra hne
    exact hu (ind u (lt_of_le_of_ne bot_le (Ne.symm hne)))
  rw [hu0] at hu
  obtain ⟨w, -, hw₁, hw₂⟩ := isPreconnected_closed_iff.1 (isPreconnected_univ (α := S))
    {w | R (.agree (part i w) 1) (.agree (part i 0) 0)}
    {w | R (.agree (part i 0) 0) (.agree (part i w) 1)}
    (cont (up (part i 0) 1 0)) (cont (low (part i 0) 1 0))
    (fun w _ => h.total _ _)
    ⟨v, trivial, h.trans _ _ _ hv ((ord (e v) 0 0).2 bot_le)⟩
    ⟨u, trivial, (h.total _ _).resolve_left hu⟩
  have hw0 : e w = 0 := le_antisymm ((cut w 0).1 hw₂) bot_le
  have huw : u ≤ w := by
    by_contra hlt
    exact hu (h.trans _ _ _ ((ord u w 1).2 (not_le.1 hlt).le) hw₁)
  have hwv : w ≤ v := by
    by_contra hlt
    exact hv0 (le_antisymm (hw0 ▸ mono (not_le.1 hlt).le) bot_le)
  have hfin := comp w v hwv (by rw [hw0]; exact hw₁) hv
  have huw' : (u : ℝ) ≤ w := huw
  rw [hw0] at hfin
  rw [hu0]
  linarith

theorem coe_symm (u : S) : ((σ u : S) : ℝ) = 1 - u := rfl

/-- One round of backward reasoning, `D = d₂ ∘ d₁` in the paper: from the portion `x` of
the first player to the portion that he can ask for one round earlier. -/
def round (e e' : S → S) (x : S) : S := σ (e' (σ (e x)))

theorem coe_round (e e' : S → S) (x : S) : (round e e' x : ℝ) = 1 - e' (σ (e x)) := rfl

namespace IsCompensation

variable {e e' : S → S} (h : IsCompensation e) (h' : IsCompensation e')

include h in
theorem sub_le {u v : S} (huv : u ≤ v) : (e v : ℝ) - e u ≤ v - u := by
  linarith [h.gap u v huv]

include h in
theorem continuous : Continuous e := by
  refine (LipschitzWith.of_le_add fun u v => ?_ : LipschitzWith 1 fun u => (e u : ℝ)).continuous
    |> continuous_induced_rng.2
  rw [Subtype.dist_eq, Real.dist_eq]
  rcases le_total u v with huv | huv
  · have h₁ : (e u : ℝ) ≤ e v := h.mono huv
    linarith [abs_nonneg ((u : ℝ) - v)]
  · linarith [h.sub_le huv, le_abs_self ((u : ℝ) - v)]

include h' in
theorem le_round (x : S) : e x ≤ round e e' x := by
  have : (e' (σ (e x)) : ℝ) ≤ σ (e x) := h'.le_self _
  rw [coe_symm] at this
  have h₂ := coe_round e e' x
  exact Subtype.coe_le_coe.1 (by linarith)

include h h'

theorem continuous_round : Continuous (round e e') :=
  unitInterval.continuous_symm.comp
    (h'.continuous.comp (unitInterval.continuous_symm.comp h.continuous))

/-- The distance between `x` and `D x` is increasing in `x`. -/
theorem round_gap {u v : S} (huv : u ≤ v) :
    (u : ℝ) - round e e' u ≤ v - round e e' v := by
  have h₁ := h.gap u v huv
  have h₂ := h'.gap (σ (e v)) (σ (e u)) (unitInterval.symm_le_symm.2 (h.mono huv))
  rw [coe_symm, coe_symm] at h₂
  rw [coe_round, coe_round]
  linarith

/-- The fixed points of `D` form a nonempty closed interval. -/
theorem fixed_eq_Icc :
    ∃ x₁ x₂ : S, x₁ ≤ x₂ ∧ {x | round e e' x = x} = Icc x₁ x₂ := by
  set F : Set S := {x | round e e' x = x} with hF
  have hcont := h.continuous_round h'
  have hcl : IsClosed F := isClosed_eq hcont continuous_id
  have hne : F.Nonempty := by
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge
      (f := fun x : S => (x : ℝ) - round e e' x) (c := 0)
      (continuous_subtype_val.sub (continuous_subtype_val.comp hcont))
      ⟨0, by simpa using (round e e' 0).2.1⟩ ⟨1, by simpa using (round e e' 1).2.2⟩
    exact ⟨x, Subtype.ext (by simp only at hx; linarith)⟩
  obtain ⟨x₁, hx₁⟩ := hcl.isCompact.exists_isLeast hne
  obtain ⟨x₂, hx₂⟩ := hcl.isCompact.exists_isGreatest hne
  refine ⟨x₁, x₂, hx₁.2 hx₂.1, Subset.antisymm (fun x hx => ⟨hx₁.2 hx, hx₂.2 hx⟩) ?_⟩
  rintro x ⟨hl, hr⟩
  have h₁ := h.round_gap h' hl
  have h₂ := h.round_gap h' hr
  have e₁ : (round e e' x₁ : ℝ) = x₁ := congrArg _ hx₁.1
  have e₂ : (round e e' x₂ : ℝ) = x₂ := congrArg _ hx₂.1
  exact Subtype.ext (by linarith)

/-- The argument of Proposition 4 for the supremum. If every member `a` of `A'` is
protected by Lemma 3, no member lies above its image under `D`. -/
theorem le_round_of_mem {A' : Set S}
    (hA : ∀ a ∈ A', ∀ b : S, σ a < e' (σ b) → ∃ c ∈ A', b ≤ e c) :
    ∀ a ∈ A', a ≤ round e e' a := by
  intro a₀ ha₀
  obtain ⟨s, hs⟩ : ∃ s, IsLUB A' s := by
    have hcl : IsCompact (closure A') := isClosed_closure.isCompact
    obtain ⟨s, hs⟩ := hcl.exists_isGreatest ⟨a₀, subset_closure ha₀⟩
    exact ⟨s, fun a ha => hs.2 (subset_closure ha),
      fun b hb => closure_minimal (show A' ⊆ Iic b from hb) isClosed_Iic hs.1⟩
  -- it suffices to bound the supremum
  suffices hsD : (s : ℝ) ≤ round e e' s by
    have := h.round_gap h' (hs.1 ha₀)
    exact Subtype.coe_le_coe.1 (by linarith)
  by_contra hlt
  set g : ℝ := s - round e e' s with hg
  have hg0 : 0 < g := by linarith
  have hes : (e s : ℝ) ≤ round e e' s := le_round h' s
  have hb1 : (e s : ℝ) + g / 3 ≤ 1 := by linarith [s.2.2]
  let b : S := ⟨e s + g / 3, by linarith [(e s).2.1], hb1⟩
  have hbv : (b : ℝ) = e s + g / 3 := rfl
  have hesb : e s ≤ b := Subtype.coe_le_coe.1 (by linarith)
  obtain ⟨a, ha, hsa⟩ : ∃ a ∈ A', (s : ℝ) - g / 3 < a := by
    by_contra hno
    push Not at hno
    have h0 : 0 ≤ (s : ℝ) - g / 3 := le_trans a₀.2.1 (hno a₀ ha₀)
    let c : S := ⟨s - g / 3, h0, by linarith [s.2.2]⟩
    have : (s : ℝ) ≤ c := hs.2 fun a ha => Subtype.coe_le_coe.1 (hno a ha)
    have hc : (c : ℝ) = s - g / 3 := rfl
    linarith
  have hstep := h'.sub_le (unitInterval.symm_le_symm.2 hesb)
  rw [coe_symm, coe_symm] at hstep
  have hr := coe_round e e' s
  obtain ⟨c, hc, hbc⟩ := hA a ha b (Subtype.coe_lt_coe.1 (by rw [coe_symm]; linarith))
  have h₁ : (b : ℝ) ≤ e c := hbc
  have h₂ : (e c : ℝ) ≤ e s := h.mono (hs.1 hc)
  linarith

/-- The argument of Proposition 4 for the infimum, from Lemma 1 and the bound already
proved for the other set. -/
theorem round_le_of_mem {A' B' : Set S} (hB : ∀ c ∈ B', c ≤ round e' e c)
    (hA : ∀ a ∈ A', ∀ b : S, a < b → ∃ c ∈ B', σ b ≤ e' c) :
    ∀ a ∈ A', round e e' a ≤ a := by
  intro a ha
  have key : ∀ b : S, a < b → round e e' b ≤ b := by
    intro b hab
    obtain ⟨c, hc, hbc⟩ := hA a ha b hab
    have h₁ : (σ b : S) ≤ (e' c : ℝ) := hbc
    rw [coe_symm] at h₁
    have h₂ : (c : ℝ) ≤ round e' e c := hB c hc
    rw [coe_round] at h₂
    set u : S := σ (e' c) with hu
    have huv : (u : ℝ) = 1 - e' c := rfl
    have hub : u ≤ b := Subtype.coe_le_coe.1 (by linarith)
    have hce : c ≤ σ (e u) := Subtype.coe_le_coe.1 (by rw [coe_symm]; linarith)
    have h₃ : (e' c : ℝ) ≤ e' (σ (e u)) := h'.mono hce
    have h₄ := coe_round e e' u
    have h₅ := h.round_gap h' hub
    exact Subtype.coe_le_coe.1 (by linarith)
  rcases (show a ≤ 1 from a.2.2).eq_or_lt with rfl | ha1
  · exact (round e e' 1).2.2
  have hcl : IsClosed {b | round e e' b ≤ b} :=
    isClosed_le (h.continuous_round h') continuous_id
  have hmem : a ∈ closure (Ioi a) := (closure_Ioi' (a := a) ⟨1, ha1⟩).symm ▸ self_mem_Ici
  exact closure_minimal (fun b hb => key b hb) hcl hmem

end IsCompensation

/-! ### Propositions 2–4 and the Theorem -/

/-- `Δ` in terms of the two present-value functions. -/
theorem mem_delta_iff_round {R : Player → Pref} (hR : ∀ i, TimePref i (R i))
    {e : Player → S → S}
    (cut : ∀ i u v, R i (.agree (part i v) 0) (.agree (part i u) 1) ↔ e i u ≤ v) {x y : S} :
    (x, y) ∈ Delta R ↔ y = e .row x ∧ round (e .row) (e .col) x = x := by
  have cutoff : ∀ i x y, Cutoff i (R i) x y ↔ part i y = e i (part i x) := by
    intro i x y
    have h1 : ∀ s, R i (.agree s 0) (.agree x 1) ↔ e i (part i x) ≤ part i s := by
      intro s
      have := cut i (part i x) (part i s)
      rwa [part_part, part_part] at this
    constructor
    · intro hc
      refine le_antisymm ?_ ((h1 y).1 ((hc y).2 le_rfl))
      have := (hc (part i (e i (part i x)))).1 ((h1 _).2 (by rw [part_part]))
      rwa [share_part] at this
    · intro hy s
      rw [h1, ← hy]; exact Iff.rfl
  rw [mem_delta_iff hR, cutoff, cutoff]
  change y = e .row x ∧ σ x = e .col (σ y) ↔ _
  refine and_congr_right fun hy => ?_
  rw [round, ← hy]
  exact ⟨fun hx => by rw [← hx, unitInterval.symm_symm],
    fun hx => by rw [← hx, unitInterval.symm_symm]⟩

/-- Everything the Theorem needs, under the weakest assumptions: the equilibrium sets are
the projections of `Δ`, and `Δ` is a segment parallel to the diagonal. -/
theorem characterization {R : Player → Pref} (hR : ∀ i, WeakAxioms i (R i))
    {k : Player} (hk : Impatient k (R k)) :
    PEP R .row = Delta₁ R ∧ PEP R .col = Delta₂ R ∧
    ∃ x₁ x₂ : S, ∃ ε ≥ (0 : ℝ), x₁ ≤ x₂ ∧ ε ≤ x₁ ∧
      ∀ x y : S, (x, y) ∈ Delta R ↔ x ∈ Icc x₁ x₂ ∧ (y : ℝ) = x - ε := by
  have hT := fun i => (hR i).toTimePref
  choose e he cut using fun i => (hR i).exists_compensation
  have hΔ : ∀ x y : S, (x, y) ∈ Delta R ↔ y = e .row x ∧ round (e .row) (e .col) x = x :=
    fun x y => mem_delta_iff_round hT cut
  -- the equilibrium sets in portions
  let P : Player → Set S := fun i => {u | part i u ∈ PEP R i}
  have cut' : ∀ i u v, R i (.agree (part i u) 1) (.agree (part i v) 0) → v ≤ e i u := by
    intro i u v h
    have := (hT i).trans _ _ _ ((cut i u (e i u)).2 le_rfl) h
    rw [(hT i).agree_iff, share_part, share_part] at this
    exact this
  have other_part : ∀ i (v : S), part i v = part (other i) (σ v) := by
    intro i v; cases i <;> simp [part]
  have L1 : ∀ i, ∀ a ∈ P i, ∀ b : S, a < b → ∃ c ∈ P (other i), σ b ≤ e (other i) c := by
    intro i a ha b hab
    obtain ⟨c, hc, hcb⟩ := exists_counter_of_better hR hk (b := part i b) ha
      (by rw [share_part, share_part]; exact hab)
    refine ⟨part (other i) c, by simpa [P, part_part] using hc, cut' _ _ _ ?_⟩
    rwa [part_part, ← other_part]
  have L3 : ∀ i, ∀ a ∈ P i, ∀ b : S, σ a < e (other i) (σ b) → ∃ c ∈ P i, b ≤ e i c := by
    intro i a ha b hab
    have hbet : Better (R (other i)) (.agree (part i b) 1) (.agree (part i a) 0) := by
      have hn : ¬ R (other i) (.agree (part i a) 0) (.agree (part i b) 1) := by
        rw [other_part i a, other_part i b, cut]; exact not_le.2 hab
      exact ⟨((hT _).total _ _).resolve_right hn, hn⟩
    obtain ⟨c, hc, hcb⟩ := exists_threat_of_better hR hk ha hbet
    exact ⟨part i c, by simpa [P, part_part] using hc, cut' _ _ _ (by rwa [part_part])⟩
  have up : ∀ i, ∀ a ∈ P i, a ≤ round (e i) (e (other i)) a := fun i =>
    (he i).le_round_of_mem (he _) (L3 i)
  have fix : ∀ i, ∀ a ∈ P i, round (e i) (e (other i)) a = a := fun i a ha =>
    le_antisymm ((he i).round_le_of_mem (he _) (by simpa using up (other i)) (L1 i) a ha)
      (up i a ha)
  have mem_of : ∀ {x y}, (x, y) ∈ Delta R → x ∈ PEP R .row ∧ y ∈ PEP R .col := by
    intro x y h
    obtain ⟨h₁, h₂⟩ := (mem_delta_iff hT).1 h
    exact ⟨mem_pep_of_cutoff hT h₁ h₂, mem_pep_of_cutoff hT (i := .col) h₂ h₁⟩
  refine ⟨?_, ?_, ?_⟩
  · ext x
    exact ⟨fun hx => ⟨e .row x, (hΔ _ _).2 ⟨rfl, fix .row x hx⟩⟩, fun ⟨y, hy⟩ => (mem_of hy).1⟩
  · ext y
    refine ⟨fun hy => ?_, fun ⟨x, hx⟩ => (mem_of hx).2⟩
    have hy' : round (e .col) (e .row) (σ y) = σ y :=
      fix .col (σ y) (by simpa [P, part] using hy)
    refine ⟨σ (e .col (σ y)), (hΔ _ _).2 ?_⟩
    have h1 : y = e .row (σ (e .col (σ y))) := by
      have := congrArg unitInterval.symm hy'
      simpa [round] using this.symm
    exact ⟨h1, by rw [round, ← h1]⟩
  · obtain ⟨x₁, x₂, hx, hF⟩ := (he .row).fixed_eq_Icc (he .col)
    have memF : ∀ x, round (e .row) (e .col) x = x ↔ x ∈ Icc x₁ x₂ := fun x => by
      rw [← hF]; exact Iff.rfl
    -- the two monotone gaps pull in opposite directions along `Δ`
    have const : ∀ x, x ∈ Icc x₁ x₂ → (x₁ : ℝ) - e .row x₁ = x - e .row x := by
      intro x hx'
      have f₁ := congrArg Subtype.val ((memF x₁).2 ⟨le_rfl, hx⟩)
      have f₂ := congrArg Subtype.val ((memF x).2 hx')
      rw [coe_round] at f₁ f₂
      have g₁ := (he .row).gap x₁ x hx'.1
      have g₂ := (he .col).gap (σ (e .row x)) (σ (e .row x₁))
        (unitInterval.symm_le_symm.2 ((he .row).mono hx'.1))
      rw [coe_symm, coe_symm] at g₂
      linarith
    refine ⟨x₁, x₂, x₁ - e .row x₁, sub_nonneg.2 ((he .row).le_self x₁), hx,
      sub_le_self _ (e .row x₁).2.1, fun x y => ?_⟩
    rw [hΔ, memF, and_comm]
    refine and_congr_right fun hx' => ?_
    rw [const x hx', sub_sub_cancel, Subtype.ext_iff]

/-- **Proposition 2.** The set `Δ` is not empty.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Proposition 2. -/
theorem proposition2 {R : Player → Pref} (hR : ∀ i, Axioms i (R i)) : (Delta R).Nonempty := by
  obtain ⟨-, -, x₁, x₂, ε, hε, hx, hε₁, h⟩ :=
    characterization (fun i => (hR i).weak) (hR .row).impatient
  exact ⟨(x₁, ⟨x₁ - ε, by linarith, by linarith [x₁.2.2]⟩), (h _ _).2 ⟨⟨le_rfl, hx⟩, rfl⟩⟩

/-- **Proposition 3.** The set `Δ` is a closed segment parallel to the diagonal: `x` runs
through a closed interval and `y = x - ε` for a constant `ε ≥ 0`. The bound `ε ≤ x₁` says
that the whole segment lies in the unit square.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Proposition 3. -/
theorem proposition3 {R : Player → Pref} (hR : ∀ i, Axioms i (R i)) :
    ∃ x₁ x₂ : S, ∃ ε ≥ (0 : ℝ), x₁ ≤ x₂ ∧ ε ≤ x₁ ∧
      ∀ x y : S, (x, y) ∈ Delta R ↔ x ∈ Icc x₁ x₂ ∧ (y : ℝ) = x - ε :=
  (characterization (fun i => (hR i).weak) (hR .row).impatient).2.2

/-- **Proposition 4.** Every member of `A` lies in `Δ₁`, and every member of `B` in `Δ₂`.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Proposition 4. -/
theorem proposition4 {R : Player → Pref} (hR : ∀ i, Axioms i (R i)) :
    PEP R .row ⊆ Delta₁ R ∧ PEP R .col ⊆ Delta₂ R :=
  have h := characterization (fun i => (hR i).weak) (hR .row).impatient
  ⟨h.1.subset, h.2.1.subset⟩

/-- The conclusion of the paper's Theorem: `A = Δ₁` and `B = Δ₂` are nonempty closed
intervals, and `B = A - ε` for some `ε ≥ 0`. -/
structure Conclusion (R : Player → Pref) : Prop where
  /-- `A = Δ₁`. -/
  first_eq : PEP R .row = Delta₁ R
  /-- `B = Δ₂`. -/
  second_eq : PEP R .col = Delta₂ R
  /-- `A` is a nonempty closed interval. -/
  first_interval : ∃ x₁ x₂ : S, x₁ ≤ x₂ ∧ PEP R .row = Icc x₁ x₂
  /-- `B` is a nonempty closed interval. -/
  second_interval : ∃ y₁ y₂ : S, y₁ ≤ y₂ ∧ PEP R .col = Icc y₁ y₂
  /-- `B` is `A` moved down by a constant. -/
  shift : ∃ ε ≥ (0 : ℝ), ((↑) '' PEP R .col : Set ℝ) = (fun a => a - ε) '' ((↑) '' PEP R .row)

/-- The Theorem under weaker assumptions: delay may be costless for one of the players, and
stationarity (A-3) is not used.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Theorem. -/
theorem main_theorem_weak {R : Player → Pref} (hR : ∀ i, WeakAxioms i (R i))
    {k : Player} (hk : Impatient k (R k)) : Conclusion R := by
  obtain ⟨hA, hB, x₁, x₂, ε, hε, hx, hε₁, h⟩ := characterization hR hk
  have hx' : (x₁ : ℝ) ≤ x₂ := hx
  -- every point of the interval has a partner in `Δ`, and conversely
  have down : ∀ x ∈ Icc x₁ x₂, ∃ y : S, (y : ℝ) = x - ε := fun x hxI =>
    ⟨⟨x - ε, by linarith [show (x₁ : ℝ) ≤ x from hxI.1], by linarith [x.2.2]⟩, rfl⟩
  have hA' : PEP R .row = Icc x₁ x₂ := by
    rw [hA]
    ext x
    refine ⟨fun ⟨y, hy⟩ => ((h x y).1 hy).1, fun hxI => ?_⟩
    obtain ⟨y, hy⟩ := down x hxI
    exact ⟨y, (h x y).2 ⟨hxI, hy⟩⟩
  obtain ⟨y₁, hy₁⟩ := down x₁ ⟨le_rfl, hx⟩
  obtain ⟨y₂, hy₂⟩ := down x₂ ⟨hx, le_rfl⟩
  have hB' : ∀ y, y ∈ PEP R .col ↔ ∃ x ∈ Icc x₁ x₂, (y : ℝ) = x - ε := by
    intro y
    rw [hB]
    exact ⟨fun ⟨x, hy⟩ => ⟨x, (h x y).1 hy⟩, fun ⟨x, hy⟩ => ⟨x, (h x y).2 hy⟩⟩
  refine ⟨hA, hB, ⟨x₁, x₂, hx, hA'⟩, ⟨y₁, y₂, ?_, ?_⟩, ε, hε, ?_⟩
  · exact Subtype.coe_le_coe.1 (by linarith)
  · ext y
    rw [hB']
    constructor
    · rintro ⟨x, ⟨hl, hr⟩, hy⟩
      have hl' : (x₁ : ℝ) ≤ x := hl
      have hr' : (x : ℝ) ≤ x₂ := hr
      exact ⟨Subtype.coe_le_coe.1 (by linarith), Subtype.coe_le_coe.1 (by linarith)⟩
    · rintro ⟨hl, hr⟩
      have hl' : (y₁ : ℝ) ≤ y := hl
      have hr' : (y : ℝ) ≤ y₂ := hr
      exact ⟨⟨y + ε, by linarith [y.2.1], by linarith [x₂.2.2]⟩,
        ⟨Subtype.coe_le_coe.1 (by simp only; linarith),
          Subtype.coe_le_coe.1 (by simp only; linarith)⟩, by simp⟩
  · ext r
    simp only [mem_image, hB', hA']
    constructor
    · rintro ⟨y, ⟨x, hxI, hy⟩, rfl⟩
      exact ⟨x, ⟨x, hxI, rfl⟩, hy.symm⟩
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
      obtain ⟨y, hy⟩ := down x hxI
      exact ⟨y, ⟨x, hxI, hy⟩, hy⟩

/-- **Theorem.** Under (A-1)–(A-5), with (A-4) read as continuity in both directions, the
sets of perfect equilibrium partitions are `A = Δ₁` and `B = Δ₂`. They are nonempty closed
intervals and `B = A - ε` for some `ε ≥ 0`.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Theorem. -/
theorem main_theorem {R : Player → Pref} (hR : ∀ i, Axioms i (R i)) : Conclusion R :=
  main_theorem_weak (fun i => (hR i).weak) (hR .row).impatient

/-! ## 4. The two families -/

/-- Reading off a cutoff from the portion that makes player `i` indifferent. -/
theorem cutoff_iff_of_threshold {i : Player} {R : Pref} {x y : S} {m : ℝ} (hm₀ : 0 ≤ m)
    (hm₁ : m ≤ 1) (h : ∀ s, R (.agree s 0) (.agree x 1) ↔ m ≤ share i s) :
    Cutoff i R x y ↔ share i y = m := by
  constructor
  · intro hc
    refine le_antisymm ?_ ((h y).1 ((hc y).2 le_rfl))
    have hs : share i (part i ⟨m, hm₀, hm₁⟩) = m := share_part i _
    exact ((hc _).1 ((h _).2 hs.ge)).trans hs.le
  · intro hy s
    rw [h, hy]

namespace IsFixedCost

variable {i : Player} {c : ℝ} {R : Pref} (h : IsFixedCost i c R)
include h

theorem timePref (hc : 0 ≤ c) : TimePref i R where
  total := h.total
  trans := h.trans
  pie r s t hs := by simp only [Better, h.agree_iff]; constructor <;> linarith
  time s t₁ t₂ ht := by
    rw [h.agree_iff]
    have : (t₁ : ℝ) ≤ t₂ := by exact_mod_cast ht
    linarith [mul_le_mul_of_nonneg_left this hc]
  disagree := h.disagree
  disagree_lt := h.disagree_lt

/-- A nonnegative bargaining cost satisfies everything the Theorem uses. -/
theorem weakAxioms (hc : 0 ≤ c) : WeakAxioms i R where
  toTimePref := h.timePref hc
  upper r r₀ s t₁ t₂ hlim hr := by
    simp only [h.agree_iff] at hr ⊢
    exact ge_of_tendsto' ((((continuous_share i).tendsto r₀).comp hlim).sub_const _) hr
  lower r r₀ s t₁ t₂ hlim hr := by
    simp only [h.agree_iff] at hr ⊢
    exact le_of_tendsto' ((((continuous_share i).tendsto r₀).comp hlim).sub_const _) hr
  compensation r s r' s' h₁ h₂ _ := by
    simp only [Indiff, h.agree_iff, Nat.cast_one, Nat.cast_zero] at h₁ h₂
    linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- A positive bargaining cost satisfies (A-1)–(A-5).

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §2. -/
theorem axioms (hc : 0 < c) : Axioms i R where
  total := h.total
  trans := h.trans
  pie := (h.timePref hc.le).pie
  time s t₁ t₂ _ ht := by
    have : (t₁ : ℝ) < t₂ := by exact_mod_cast ht
    have := mul_lt_mul_of_pos_left this hc
    simp only [Better, h.agree_iff]
    constructor <;> linarith
  disagree := h.disagree_lt
  stationary r s t₁ t₂ := by
    rw [h.agree_iff, h.agree_iff]
    push_cast
    constructor <;> intro _ <;> linarith
  upper := (h.weakAxioms hc.le).upper
  upper_disagree _ r₀ t _ _ := h.disagree r₀ t
  compensation := (h.weakAxioms hc.le).compensation
  lower := (h.weakAxioms hc.le).lower

theorem impatient (hc : 0 < c) : Impatient i R := (h.axioms hc).impatient

theorem shiftInvariant (hc : 0 ≤ c) : ShiftInvariant R := by
  have hT := h.timePref hc
  rintro (⟨r, t⟩ | _) (⟨s, t'⟩ | _) hab
  · simp only [Outcome.delay, h.agree_iff] at hab ⊢
    push_cast
    linarith
  · exact h.disagree _ _
  · exact h.trans _ _ _ hab (hT.time s t' (t' + 1) (Nat.le_succ _))
  · exact hab

theorem cutoff_iff {x y : S} (hc : 0 ≤ c) :
    Cutoff i R x y ↔ share i y = max (share i x - c) 0 :=
  cutoff_iff_of_threshold (le_max_right _ _)
    (max_le (by linarith [share_le_one i x]) zero_le_one) fun s => by
      rw [h.agree_iff]
      simp only [Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, sub_zero, max_le_iff,
        share_nonneg i s, and_true]

end IsFixedCost

namespace IsDiscounting

variable {i : Player} {δ : ℝ} {R : Pref} (h : IsDiscounting i δ R)
include h

theorem timePref (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) : TimePref i R where
  total := h.total
  trans := h.trans
  pie r s t hs := by
    by_cases hδ : δ = 0
    · simp only [Better, h.agree_iff_zero hδ]
      constructor
      · exact .inr ⟨trivial, hs.le⟩
      · rintro (h' | ⟨-, h'⟩)
        · omega
        · linarith
    · have := pow_pos (lt_of_le_of_ne h₀ (Ne.symm hδ)) t
      simp only [Better, h.agree_iff hδ, mul_le_mul_iff_left₀ this]
      exact ⟨hs.le, not_le.2 hs⟩
  time s t₁ t₂ ht := by
    by_cases hδ : δ = 0
    · rw [h.agree_iff_zero hδ]
      rcases ht.eq_or_lt with h' | h'
      · exact .inr ⟨h', le_rfl⟩
      · exact .inl h'
    · rw [h.agree_iff hδ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h₀ h₁ ht) (share_nonneg i s)
  disagree := h.disagree
  disagree_lt := h.disagree_lt

/-- Every discounting factor in `[0, 1]` satisfies what the Theorem uses, also `δ = 1`. -/
theorem weakAxioms (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) : WeakAxioms i R where
  toTimePref := h.timePref h₀ h₁
  upper r r₀ s t₁ t₂ hlim hr := by
    have hl := ((continuous_share i).tendsto r₀).comp hlim
    by_cases hδ : δ = 0
    · simp only [h.agree_iff_zero hδ] at hr ⊢
      by_cases ht : t₁ < t₂
      · exact .inl ht
      · simp only [ht, false_or] at hr ⊢
        exact ⟨(hr 0).1, ge_of_tendsto' hl fun n => (hr n).2⟩
    · simp only [h.agree_iff hδ] at hr ⊢
      exact ge_of_tendsto' (hl.mul_const _) hr
  lower r r₀ s t₁ t₂ hlim hr := by
    have hl := ((continuous_share i).tendsto r₀).comp hlim
    by_cases hδ : δ = 0
    · simp only [h.agree_iff_zero hδ] at hr ⊢
      by_cases ht : t₂ < t₁
      · exact .inl ht
      · simp only [ht, false_or] at hr ⊢
        exact ⟨(hr 0).1, le_of_tendsto' hl fun n => (hr n).2⟩
    · simp only [h.agree_iff hδ] at hr ⊢
      exact le_of_tendsto' (hl.mul_const _) hr
  compensation r s r' s' h₂ h₃ hs := by
    by_cases hδ : δ = 0
    · simp only [Indiff, h.agree_iff_zero hδ] at h₂
      omega
    · simp only [Indiff, h.agree_iff hδ, pow_one, pow_zero, mul_one] at h₂ h₃
      have e₁ := le_antisymm h₂.1 h₂.2
      have e₂ := le_antisymm h₃.1 h₃.2
      have hr : share i r ≤ share i r' := by
        have hpos := lt_of_le_of_ne h₀ (Ne.symm hδ)
        exact (mul_le_mul_iff_left₀ hpos).1 (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hr (sub_nonneg.2 h₁)]

theorem impatient (h₁ : δ < 1) : Impatient i R := by
  intro s hs
  by_cases hδ : δ = 0
  · simp [Better, h.agree_iff_zero hδ]
  · simp only [Better, h.agree_iff hδ, pow_one, pow_zero, mul_one]
    constructor <;> nlinarith

/-- A discounting factor in `[0, 1)` satisfies (A-1)–(A-5). The paper also allows `δ = 1`,
which violates (A-2).

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §2. -/
theorem axioms (h₀ : 0 ≤ δ) (h₁ : δ < 1) : Axioms i R where
  total := h.total
  trans := h.trans
  pie := (h.timePref h₀ h₁.le).pie
  time s t₁ t₂ hs ht := by
    by_cases hδ : δ = 0
    · simp only [Better, h.agree_iff_zero hδ]
      exact ⟨.inl ht, by omega⟩
    · have := pow_lt_pow_right_of_lt_one₀ (lt_of_le_of_ne h₀ (Ne.symm hδ)) h₁ ht
      have := mul_lt_mul_of_pos_left this hs
      simp only [Better, h.agree_iff hδ]
      exact ⟨this.le, not_le.2 this⟩
  disagree := h.disagree_lt
  stationary r s t₁ t₂ := by
    by_cases hδ : δ = 0
    · simp [h.agree_iff_zero hδ]
    · have hpos := lt_of_le_of_ne h₀ (Ne.symm hδ)
      have key : ∀ t, R (.agree r t) (.agree s (t + 1)) ↔ share i s * δ ≤ share i r := by
        intro t
        rw [h.agree_iff hδ, pow_succ', ← mul_assoc, mul_le_mul_iff_left₀ (pow_pos hpos t)]
      rw [key, key]
  upper := (h.weakAxioms h₀ h₁.le).upper
  upper_disagree _ r₀ t _ _ := h.disagree r₀ t
  compensation := (h.weakAxioms h₀ h₁.le).compensation
  lower := (h.weakAxioms h₀ h₁.le).lower

theorem shiftInvariant (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) : ShiftInvariant R := by
  have hT := h.timePref h₀ h₁
  rintro (⟨r, t⟩ | _) (⟨s, t'⟩ | _) hab
  · by_cases hδ : δ = 0
    · simpa [Outcome.delay, h.agree_iff_zero hδ] using hab
    · simp only [Outcome.delay, h.agree_iff hδ, pow_succ, ← mul_assoc] at hab ⊢
      exact mul_le_mul_of_nonneg_right hab h₀
  · exact h.disagree _ _
  · exact h.trans _ _ _ hab (hT.time s t' (t' + 1) (Nat.le_succ _))
  · exact hab

theorem cutoff_iff {x y : S} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) :
    Cutoff i R x y ↔ share i y = δ * share i x :=
  cutoff_iff_of_threshold (mul_nonneg h₀ (share_nonneg i x))
    ((mul_le_of_le_one_left (share_nonneg i x) h₁).trans (share_le_one i x)) fun s => by
      by_cases hδ : δ = 0
      · simp [h.agree_iff_zero hδ, hδ, share_nonneg]
      · rw [h.agree_iff hδ, pow_one, pow_zero, mul_one, mul_comm]

end IsDiscounting

section Conclusions

variable {R : Player → Pref}

/-- With fixed bargaining costs, `Δ` is given by `y = max (x - c₁) 0` and
`x = min (y + c₂) 1`. -/
theorem mem_delta_fixedCost {c₁ c₂ : ℝ} (h₁ : IsFixedCost .row c₁ (R .row))
    (h₂ : IsFixedCost .col c₂ (R .col)) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) {x y : S} :
    (x, y) ∈ Delta R ↔ (y : ℝ) = max (x - c₁) 0 ∧ (x : ℝ) = min (y + c₂) 1 := by
  have hT : ∀ i, TimePref i (R i) := fun i => by
    cases i
    exacts [h₁.timePref hc₁, h₂.timePref hc₂]
  rw [mem_delta_iff hT, h₁.cutoff_iff hc₁, h₂.cutoff_iff hc₂]
  simp only [share_row, share_col]
  refine and_congr_right fun _ => ?_
  rcases le_total ((y : ℝ) + c₂) 1 with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    constructor <;> intro _ <;> linarith
  · rw [min_eq_right h, max_eq_right (by linarith)]
    constructor <;> intro _ <;> linarith

/-- With fixed bargaining costs that are not both zero, the Theorem applies. -/
theorem conclusion_fixedCost {c₁ c₂ : ℝ} (h₁ : IsFixedCost .row c₁ (R .row))
    (h₂ : IsFixedCost .col c₂ (R .col)) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hpos : 0 < max c₁ c₂) :
    Conclusion R := by
  have hW : ∀ i, WeakAxioms i (R i) := fun i => by
    cases i
    exacts [h₁.weakAxioms hc₁, h₂.weakAxioms hc₂]
  rcases lt_max_iff.1 hpos with h | h
  · exact main_theorem_weak hW (h₁.impatient h)
  · exact main_theorem_weak hW (h₂.impatient h)

/-- **Conclusion 1 (1).** If `c₁ > c₂`, the only perfect equilibrium partition is `c₂`,
or the whole pie when `c₂ > 1`.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Conclusion 1. -/
theorem conclusion1_gt {c₁ c₂ : ℝ} (h₁ : IsFixedCost .row c₁ (R .row))
    (h₂ : IsFixedCost .col c₂ (R .col)) (hc₂ : 0 ≤ c₂) (hc : c₂ < c₁) (s : S) :
    s ∈ PEP R .row ↔ (s : ℝ) = min c₂ 1 := by
  have hc₁ : 0 ≤ c₁ := hc₂.trans hc.le
  rw [(conclusion_fixedCost h₁ h₂ hc₁ hc₂ (lt_max_of_lt_left (hc₂.trans_lt hc))).first_eq]
  simp only [Delta₁, mem_ofPred_eq, mem_delta_fixedCost h₁ h₂ hc₁ hc₂]
  constructor
  · rintro ⟨y, hy, hx⟩
    have : (y : ℝ) = 0 := by
      rw [hy]
      refine max_eq_right ?_
      by_contra hlt
      rw [max_eq_left (not_le.1 hlt).le] at hy
      linarith [min_le_left ((y : ℝ) + c₂) 1]
    rwa [this, zero_add] at hx
  · intro hs
    refine ⟨0, ?_, by simpa using hs⟩
    rw [max_eq_right (by linarith [min_le_left c₂ 1])]
    rfl

/-- **Conclusion 1 (2).** If `c₁ = c₂ = c`, the perfect equilibrium partitions are
exactly those that give player 1 at least `c`, or the whole pie when `c > 1`.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Conclusion 1. -/
theorem conclusion1_eq {c : ℝ} (h₁ : IsFixedCost .row c (R .row))
    (h₂ : IsFixedCost .col c (R .col)) (hc : 0 ≤ c) (s : S) :
    s ∈ PEP R .row ↔ min c 1 ≤ (s : ℝ) := by
  rcases hc.eq_or_lt with rfl | hc
  · -- without any cost of delay the Theorem does not apply, but Proposition 1 still does
    refine ⟨fun _ => (min_le_left _ _).trans s.2.1, fun _ => ?_⟩
    have hT : ∀ i, TimePref i (R i) := fun i => by
      cases i
      exacts [h₁.timePref le_rfl, h₂.timePref le_rfl]
    exact mem_pep_of_cutoff hT (y := s)
      ((h₁.cutoff_iff le_rfl).2 (by rw [sub_zero, max_eq_left (share_nonneg _ _)]))
      ((h₂.cutoff_iff le_rfl).2 (by rw [sub_zero, max_eq_left (share_nonneg _ _)]))
  rw [(conclusion_fixedCost h₁ h₂ hc.le hc.le (lt_max_of_lt_left hc)).first_eq]
  simp only [Delta₁, mem_ofPred_eq, mem_delta_fixedCost h₁ h₂ hc.le hc.le]
  constructor
  · rintro ⟨y, -, hx⟩
    rw [hx]
    exact min_le_min_right _ (by linarith [y.2.1])
  · intro hs
    refine ⟨⟨max (s - c) 0, le_max_right _ _, max_le (by linarith [s.2.2]) zero_le_one⟩, rfl, ?_⟩
    simp only
    rcases le_total c s with h | h
    · rw [max_eq_left (by linarith), sub_add_cancel, min_eq_left s.2.2]
    · rw [max_eq_right (by linarith), zero_add]
      rcases le_total c 1 with h' | h'
      · rw [min_eq_left h'] at hs ⊢; linarith
      · rw [min_eq_right h'] at hs ⊢; linarith [s.2.2]

/-- **Conclusion 1 (3).** If `c₁ < c₂`, player 1 gets the whole pie.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Conclusion 1. -/
theorem conclusion1_lt {c₁ c₂ : ℝ} (h₁ : IsFixedCost .row c₁ (R .row))
    (h₂ : IsFixedCost .col c₂ (R .col)) (hc₁ : 0 ≤ c₁) (hc : c₁ < c₂) (s : S) :
    s ∈ PEP R .row ↔ s = 1 := by
  have hc₂ : 0 ≤ c₂ := hc₁.trans hc.le
  rw [(conclusion_fixedCost h₁ h₂ hc₁ hc₂ (lt_max_of_lt_right (hc₁.trans_lt hc))).first_eq]
  simp only [Delta₁, mem_ofPred_eq, mem_delta_fixedCost h₁ h₂ hc₁ hc₂]
  constructor
  · rintro ⟨y, hy, hx⟩
    refine Subtype.ext ?_
    rcases min_choice ((y : ℝ) + c₂) 1 with h | h
    · linarith [le_max_left ((s : ℝ) - c₁) 0]
    · exact hx.trans h
  · rintro rfl
    refine ⟨⟨max (1 - c₁) 0, le_max_right _ _, max_le (by linarith) zero_le_one⟩, by simp, ?_⟩
    simp only
    rw [min_eq_right (by linarith [le_max_left (1 - c₁) 0])]
    rfl

/-- **Conclusion 2.** With discounting factors `δ₁, δ₂ ∈ [0, 1]` that are not both 1, the
only perfect equilibrium partition is `(1 - δ₂) / (1 - δ₁ δ₂)`.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Conclusion 2. -/
theorem conclusion2 {δ₁ δ₂ : ℝ} (h₁ : IsDiscounting .row δ₁ (R .row))
    (h₂ : IsDiscounting .col δ₂ (R .col)) (h₁₀ : 0 ≤ δ₁) (h₁₁ : δ₁ ≤ 1) (h₂₀ : 0 ≤ δ₂)
    (h₂₁ : δ₂ ≤ 1) (hlt : δ₁ < 1 ∨ δ₂ < 1) (s : S) :
    s ∈ PEP R .row ↔ (s : ℝ) = (1 - δ₂) / (1 - δ₁ * δ₂) := by
  have hW : ∀ i, WeakAxioms i (R i) := fun i => by
    cases i
    exacts [h₁.weakAxioms h₁₀ h₁₁, h₂.weakAxioms h₂₀ h₂₁]
  have hC : Conclusion R := by
    rcases hlt with h | h
    · exact main_theorem_weak hW (h₁.impatient h)
    · exact main_theorem_weak hW (h₂.impatient h)
  have hpos : 0 < 1 - δ₁ * δ₂ := by
    rcases hlt with h | h <;> nlinarith
  rw [hC.first_eq, eq_div_iff hpos.ne']
  simp only [Delta₁, mem_ofPred_eq, mem_delta_iff fun i => (hW i).toTimePref,
    h₁.cutoff_iff h₁₀ h₁₁, h₂.cutoff_iff h₂₀ h₂₁, share_row, share_col]
  constructor
  · rintro ⟨y, hy, hx⟩
    rw [hy] at hx
    linarith
  · intro hs
    exact ⟨⟨δ₁ * s, mul_nonneg h₁₀ s.2.1, (mul_le_of_le_one_left s.2.1 h₁₁).trans s.2.2⟩, rfl, by
      simp only; linarith⟩

end Conclusions

/-! ### Delay when the bargaining costs are equal -/

/-- A perfect equilibrium can be built from its first round: the residual strategies after
every first offer are a perfect equilibrium, and the first two decisions are optimal. -/
theorem isPerfect_of_first_round {R : Player → Pref} {i : Player} {p q : Strategy}
    (hsub : ∀ s, IsPerfect R (other i) (q.after [s]) (p.after [s]))
    (h₁ : ∀ p', ¬ Better (R i) (outcome p' q) (outcome p q))
    (h₂ : ∀ s, q.accept [] s = true → ∀ q',
      ¬ Better (R (other i)) (outcome q' (p.after [s])) (.agree s 0))
    (h₃ : ∀ s, q.accept [] s = false →
      R (other i) (outcome (q.after [s]) (p.after [s])) (.agree s 0)) :
    IsPerfect R i p q where
  propose_first
    | [], _, p' => by simpa using h₁ p'
    | s :: l, hl, p' => by
      simpa [Strategy.after_after] using
        (hsub s).propose_second l (by simpa [Nat.even_add_one] using hl) p'
  accept_first
    | [], s, hl, _, _ => by simp at hl
    | r :: l, s, hl, ha, p' => by
      simpa [Strategy.after_after] using
        (hsub r).accept_second l s (by simpa [Nat.odd_add_one] using hl) ha p'
  reject_first
    | [], s, hl, _ => by simp at hl
    | r :: l, s, hl, ha => by
      simpa [Strategy.after_after] using
        (hsub r).reject_second l s (by simpa [Nat.odd_add_one] using hl) ha
  propose_second
    | [], hl, _ => by simp at hl
    | s :: l, hl, q' => by
      simpa [Strategy.after_after] using
        (hsub s).propose_first l (by simpa [Nat.odd_add_one] using hl) q'
  accept_second
    | [], s, _, ha, q' => by simpa using h₂ s ha q'
    | r :: l, s, hl, ha, q' => by
      simpa [Strategy.after_after] using
        (hsub r).accept_first l s (by simpa [Nat.even_add_one] using hl) ha q'
  reject_second
    | [], s, _, ha => by simpa using h₃ s ha
    | r :: l, s, hl, ha => by
      simpa [Strategy.after_after] using
        (hsub r).reject_first l s (by simpa [Nat.even_add_one] using hl) ha

/-- Player 1's strategy in the example of §6: first offer `x₀`, then the stationary strategy
for the pair `(y + c, y)` where `y = ε (first offer)`. The map `z` returns the partition
`y + c`. -/
noncomputable def signalFirst (x₀ : S) (ε z : S → S) : Strategy where
  propose
    | [] => x₀
    | s :: _ => z s
  accept
    | [], _ => true
    | s :: _, r => decide ((ε s : ℝ) ≤ r)

/-- Player 2's strategy in the example of §6: accept the first offer when it is at most `c`,
otherwise offer `ε (first offer)`. -/
noncomputable def signalSecond (c : ℝ) (ε z : S → S) : Strategy where
  propose
    | [] => 0
    | s :: _ => ε s
  accept
    | [], s => decide ((s : ℝ) ≤ c)
    | s :: _, r => decide (share .col (z s) ≤ share .col r)

/-- The example of §6. Both players have the same bargaining cost `c`. Let `ε` satisfy
`ε x ≤ max 0 (x - c)` and attain its maximum at `x₀` with `ε x₀ ≥ 2 c`. Then there is a
perfect equilibrium in which agreement is reached only in the second period, on `ε x₀`.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §6. -/
theorem delayed_agreement {R : Player → Pref} {c : ℝ} (hc : 0 < c)
    (h₁ : IsFixedCost .row c (R .row)) (h₂ : IsFixedCost .col c (R .col))
    {ε : S → S} (hε : ∀ x, (ε x : ℝ) ≤ max 0 (x - c)) {x₀ : S} (hmax : ∀ x, ε x ≤ ε x₀)
    (hx₀ : 2 * c ≤ ε x₀) :
    ∃ p q, IsPerfect R .row p q ∧ outcome p q = .agree (ε x₀) 2 := by
  have hT : ∀ i, TimePref i (R i) := fun i => by
    cases i
    exacts [h₁.timePref hc.le, h₂.timePref hc.le]
  have hS : ∀ i, ShiftInvariant (R i) := fun i => by
    cases i
    exacts [h₁.shiftInvariant hc.le, h₂.shiftInvariant hc.le]
  have hbound : ∀ x, (ε x : ℝ) + c ≤ 1 := by
    intro x
    rcases max_cases 0 ((x : ℝ) - c) with ⟨h, -⟩ | ⟨h, -⟩ <;> have := hε x <;> rw [h] at this
    · linarith [(ε x₀).2.2]
    · linarith [x.2.2]
  let z : S → S := fun x => ⟨ε x + c, by linarith [(ε x).2.1], hbound x⟩
  have hz : ∀ x, (z x : ℝ) = ε x + c := fun _ => rfl
  set p := signalFirst x₀ ε z
  set q := signalSecond c ε z
  have hp : ∀ s, p.after [s] = stationary .row (z s) (ε s) := fun s => rfl
  have hq : ∀ s, q.after [s] = stationary .col (ε s) (z s) := fun s => rfl
  -- the residual strategies come from Proposition 1
  have hsub : ∀ s, IsPerfect R .col (q.after [s]) (p.after [s]) := by
    intro s
    rw [hp, hq]
    refine isPerfect_stationary (i := .col) hT ?_ ?_
    · rw [h₂.cutoff_iff hc.le, share_col, share_col, hz, max_eq_left (by linarith [hbound s])]
      ring
    · change Cutoff .row (R .row) _ _
      rw [h₁.cutoff_iff hc.le, share_row, share_row, hz, add_sub_cancel_right,
        max_eq_left (ε s).2.1]
  have hout : ∀ s, outcome (q.after [s]) (p.after [s]) = .agree (ε s) 1 := by
    intro s
    rw [hp, hq]
    exact outcome_stationary .col le_rfl
  have hεc : ∀ s : S, (s : ℝ) ≤ c → (ε s : ℝ) = 0 := by
    intro s hs
    have := hε s
    rw [max_eq_left (by linarith)] at this
    exact le_antisymm this (ε s).2.1
  have hx₀c : ¬ (x₀ : ℝ) ≤ c := fun h => by
    rw [hεc x₀ h] at hx₀
    linarith
  have hrej : q.accept [] (p.propose []) = false := by
    simpa [p, q, signalFirst, signalSecond] using hx₀c
  have hpq : outcome p q = .agree (ε x₀) 2 := by
    rw [outcome_of_reject hrej]
    change (outcome (q.after [x₀]) (p.after [x₀])).delay = _
    rw [hout]
    rfl
  refine ⟨p, q, isPerfect_of_first_round hsub ?_ ?_ ?_, hpq⟩
  · intro p'
    rw [not_better (hT _).total, hpq]
    cases ha : q.accept [] (p'.propose []) with
    | true =>
      have hs : ((p'.propose [] : S) : ℝ) ≤ c := by simpa [q, signalSecond] using ha
      rw [outcome_of_accept ha, h₁.agree_iff, share_row, share_row]
      push_cast
      linarith
    | false =>
      rw [outcome_of_reject ha]
      have hn := ((hsub (p'.propose [])).nash hT hS).2 (p'.after [p'.propose []])
      rw [hout] at hn
      refine (hT .row).trans _ _ _ ((hT .row).agree_of_le (hmax (p'.propose [])) le_rfl)
        (hS .row _ _ hn)
  · intro s ha q'
    have hs : (s : ℝ) ≤ c := by simpa [q, signalSecond] using ha
    rw [not_better (hT _).total, hp]
    refine (hT .col).trans _ _ _ ?_ (le_of_stationary (i := .col) (hT .col)
      (x := ε s) (y := z s) ?_ q').1
    · rw [h₂.agree_iff, share_col, share_col, hεc s hs]
      push_cast
      linarith
    · rw [share_col, share_col, hz]
      linarith
  · intro s ha
    have hs : ¬ (s : ℝ) ≤ c := by simpa [q, signalSecond] using ha
    have := hε s
    rw [max_eq_right (by linarith)] at this
    rw [hout]
    change R .col _ _
    rw [h₂.agree_iff, share_col, share_col]
    push_cast
    linarith

/-! ## 5. Where the printed statements need a correction -/

/-- The value of a current portion for the first player of the counterexample. There is a
gap in the values just below the portion `1/4`. -/
noncomputable def stepValue (s : S) : ℝ := if (s : ℝ) < 1 / 4 then s else s + 1

/-- The effect of one period of delay on values. A portion of at least `1/2` falls into the
gap just below `1/4`; a smaller portion falls below zero. -/
noncomputable def stepDelay (v : ℝ) : ℝ := if v < 3 / 2 then v - 3 / 2 else v - 5 / 4

/-- The utility of the first player of the counterexample. -/
noncomputable def stepUtility : Outcome → WithBot ℝ
  | .agree s t => ((stepDelay^[t] (stepValue s) : ℝ) : WithBot ℝ)
  | .disagree => ⊥

/-- The preference of the first player of the counterexample. -/
def stepPref : Pref := fun a b => stepUtility b ≤ stepUtility a

theorem stepPref_agree (r s : S) (t₁ t₂ : ℕ) :
    stepPref (.agree r t₁) (.agree s t₂) ↔
      stepDelay^[t₂] (stepValue s) ≤ stepDelay^[t₁] (stepValue r) := WithBot.coe_le_coe

theorem stepValue_strictMono : StrictMono stepValue := by
  intro r s hrs
  have : (r : ℝ) < s := hrs
  unfold stepValue
  split_ifs <;> linarith

theorem stepDelay_strictMono : StrictMono stepDelay := by
  intro v w hvw
  unfold stepDelay
  split_ifs <;> linarith

theorem stepDelay_lt (v : ℝ) : stepDelay v < v := by
  unfold stepDelay
  split_ifs <;> linarith

theorem stepValue_rightCont (s : S) : ContinuousWithinAt stepValue (Ici s) s := by
  by_cases hs : (s : ℝ) < 1 / 4
  · have hev : ∀ᶠ r : S in 𝓝 s, (r : ℝ) < 1 / 4 :=
      continuous_subtype_val.continuousAt.eventually_lt continuousAt_const hs
    have : stepValue =ᶠ[𝓝 s] fun r => (r : ℝ) := by
      filter_upwards [hev] with r hr
      exact ite_eq_left hr
    exact (continuous_subtype_val.continuousAt.congr this.symm).continuousWithinAt
  · refine ((continuous_subtype_val.add continuous_const).continuousWithinAt
      (f := fun r : S => (r : ℝ) + 1)).congr (fun r hr => ?_) ?_
    · have hr' : (s : ℝ) ≤ r := hr
      exact ite_eq_right (not_lt.2 ((not_lt.1 hs).trans hr'))
    · exact ite_eq_right hs

theorem stepDelay_rightCont (v : ℝ) : ContinuousWithinAt stepDelay (Ici v) v := by
  by_cases hv : v < 3 / 2
  · have : stepDelay =ᶠ[𝓝 v] fun w => w - 3 / 2 := by
      filter_upwards [Iio_mem_nhds hv] with w hw
      simp [stepDelay, mem_Iio.1 hw]
    exact ((continuous_sub_right _).continuousAt.congr this.symm).continuousWithinAt
  · refine ((continuous_sub_right (5 / 4 : ℝ)).continuousWithinAt).congr (fun w hw => ?_) ?_
    · simp [stepDelay, not_lt.2 ((not_lt.1 hv).trans hw)]
    · simp [stepDelay, hv]

theorem stepIterate_rightCont (t : ℕ) (s : S) :
    ContinuousWithinAt (fun r => stepDelay^[t] (stepValue r)) (Ici s) s := by
  induction t with
  | zero => exact stepValue_rightCont s
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    refine (stepDelay_rightCont _).comp ih fun r hr => ?_
    exact (stepDelay_strictMono.iterate t).monotone (stepValue_strictMono.monotone hr)

/-- The preference of the counterexample satisfies (A-1)–(A-5) exactly as printed. No
portion today is ever indifferent to a portion tomorrow, so (A-5) holds vacuously. -/
theorem stepPref_printedAxioms : PrintedAxioms .row stepPref where
  total _ _ := le_total _ _
  trans _ _ _ h₁ h₂ := le_trans h₂ h₁
  pie r s t h := by
    have := (stepDelay_strictMono.iterate t) (stepValue_strictMono (show s < r from h))
    simp only [Better, stepPref_agree]
    exact ⟨this.le, not_le.2 this⟩
  time s t₁ t₂ _ ht := by
    have hanti : StrictAnti fun t => stepDelay^[t] (stepValue s) :=
      strictAnti_nat_of_succ_lt fun t => by
        rw [Function.iterate_succ_apply']; exact stepDelay_lt _
    simp only [Better, stepPref_agree]
    exact ⟨(hanti ht).le, not_le.2 (hanti ht)⟩
  disagree s t _ := ⟨bot_le, not_le.2 (WithBot.bot_lt_coe _)⟩
  stationary r s t₁ t₂ := by
    simp only [stepPref_agree, Function.iterate_succ_apply,
      (stepDelay_strictMono.iterate _).le_iff_le]
  upper r r₀ s t₁ t₂ hlim hr := by
    simp only [stepPref_agree] at hr ⊢
    by_cases hex : ∃ n, r n ≤ r₀
    · obtain ⟨n, hn⟩ := hex
      exact (hr n).trans
        ((stepDelay_strictMono.iterate t₁).monotone (stepValue_strictMono.monotone hn))
    · push Not at hex
      have hlim' : Tendsto r atTop (𝓝[≥] r₀) :=
        tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun n => (hex n).le⟩
      exact ge_of_tendsto' ((stepIterate_rightCont t₁ r₀).tendsto.comp hlim') hr
  upper_disagree _ _ _ _ _ := bot_le
  compensation r s r' s' h _ _ := by
    exfalso
    simp only [Indiff, stepPref_agree, Function.iterate_one, Function.iterate_zero, id] at h
    have heq := le_antisymm h.1 h.2
    have := s.2.1
    have := r.2.2
    unfold stepDelay stepValue at heq
    split_ifs at heq <;> linarith

/-- The first player's cutoff in the counterexample jumps from `0` to `1/4` at the portion
`1/2`. -/
theorem stepPref_cutoff (x y : S) :
    Cutoff .row stepPref x y ↔ (y : ℝ) = if (x : ℝ) < 1 / 2 then 0 else 1 / 4 := by
  refine cutoff_iff_of_threshold (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) ?_
  intro s
  have hs := s.2.1
  have hx := x.2.2
  simp only [stepPref_agree, Function.iterate_one, Function.iterate_zero, id, share_row]
  unfold stepDelay stepValue
  split_ifs <;> constructor <;> intro _ <;> linarith

/-- The two preferences of the counterexample: the stepped preference for player 1 and a
fixed bargaining cost of `2/5` for player 2. -/
def stepPrefs : Player → Pref
  | .row => stepPref
  | .col => costPref .col (2 / 5)

theorem stepPrefs_printedAxioms (i : Player) : PrintedAxioms i (stepPrefs i) := by
  cases i
  · exact stepPref_printedAxioms
  · exact ((costPref_isFixedCost .col (2 / 5)).axioms (by norm_num)).toPrintedAxioms

/-- In the counterexample `Δ` consists of the two points `(2/5, 0)` and `(13/20, 1/4)`. -/
theorem mem_delta_stepPrefs (x y : S) :
    (x, y) ∈ Delta stepPrefs ↔
      ((x : ℝ) = 2 / 5 ∧ (y : ℝ) = 0) ∨ ((x : ℝ) = 13 / 20 ∧ (y : ℝ) = 1 / 4) := by
  rw [mem_delta_iff fun i => (stepPrefs_printedAxioms i).timePref]
  change Cutoff .row stepPref x y ∧ Cutoff .col (costPref .col (2 / 5)) y x ↔ _
  rw [stepPref_cutoff, (costPref_isFixedCost .col (2 / 5)).cutoff_iff (by norm_num),
    share_col, share_col]
  constructor
  · rintro ⟨hy, hx⟩
    split_ifs at hy with h <;> rw [hy] at hx
    · left
      rw [max_eq_left (by norm_num)] at hx
      exact ⟨by linarith, hy⟩
    · right
      rw [max_eq_left (by norm_num)] at hx
      exact ⟨by linarith, hy⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> rw [hx, hy] <;> norm_num

/-- **Counterexample to the Theorem as printed.** With (A-4) read literally, the assumptions
hold but `Δ₁` is the two-point set `{2/5, 13/20}`. Both points are perfect equilibrium
partitions. So `A = Δ₁` and "`A` is a closed interval" cannot both hold.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Theorem and
Proposition 3. -/
theorem printed_theorem_fails :
    ∃ R : Player → Pref, (∀ i, PrintedAxioms i (R i)) ∧
      (∀ x, x ∈ Delta₁ R ↔ (x : ℝ) = 2 / 5 ∨ (x : ℝ) = 13 / 20) ∧
      Delta₁ R ⊆ PEP R .row ∧ ¬ Conclusion R := by
  have hΔ : ∀ x, x ∈ Delta₁ stepPrefs ↔ (x : ℝ) = 2 / 5 ∨ (x : ℝ) = 13 / 20 := by
    intro x
    simp only [Delta₁, mem_ofPred_eq, mem_delta_stepPrefs]
    constructor
    · rintro ⟨y, h | h⟩
      exacts [.inl h.1, .inr h.1]
    · rintro (h | h)
      · exact ⟨0, .inl ⟨h, rfl⟩⟩
      · exact ⟨⟨1 / 4, by norm_num, by norm_num⟩, .inr ⟨h, rfl⟩⟩
  refine ⟨stepPrefs, stepPrefs_printedAxioms, hΔ,
    fun x ⟨y, h⟩ => (proposition1 stepPrefs_printedAxioms h).1, fun hC => ?_⟩
  obtain ⟨x₁, x₂, -, hI⟩ := hC.first_interval
  rw [hC.first_eq] at hI
  have ha : (⟨2 / 5, by norm_num, by norm_num⟩ : S) ∈ Icc x₁ x₂ := by
    rw [← hI, hΔ]; exact .inl rfl
  have hb : (⟨13 / 20, by norm_num, by norm_num⟩ : S) ∈ Icc x₁ x₂ := by
    rw [← hI, hΔ]; exact .inr rfl
  have hm : (⟨1 / 2, by norm_num, by norm_num⟩ : S) ∈ Icc x₁ x₂ :=
    ⟨ha.1.trans (Subtype.coe_le_coe.1 (by norm_num)),
      le_trans (Subtype.coe_le_coe.1 (by norm_num)) hb.2⟩
  rw [← hI, hΔ] at hm
  norm_num at hm

/-- **Conclusion 1 (1) as printed needs `c₂ ≤ 1`.** With costs `c₁ = 3 > c₂ = 2` the only
perfect equilibrium partition is `1`, and `c₂ = 2` is not a partition at all.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), Conclusion 1. -/
theorem printed_conclusion1_fails :
    ∃ R : Player → Pref, IsFixedCost .row 3 (R .row) ∧ IsFixedCost .col 2 (R .col) ∧
      (∀ s, s ∈ PEP R .row ↔ s = 1) ∧ ¬ ∃ s ∈ PEP R .row, (s : ℝ) = 2 := by
  let R : Player → Pref := fun i => costPref i (match i with | .row => 3 | .col => 2)
  have h₁ : IsFixedCost .row 3 (R .row) := costPref_isFixedCost _ _
  have h₂ : IsFixedCost .col 2 (R .col) := costPref_isFixedCost _ _
  refine ⟨R, h₁, h₂, fun s => ?_, fun ⟨s, _, hs⟩ => by linarith [s.2.2]⟩
  rw [conclusion1_gt h₁ h₂ (by norm_num) (by norm_num), Subtype.ext_iff]
  norm_num

/-- A discounting factor of 1 violates (A-2), although the paper lists it in family II.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §2. -/
theorem discount_one_violates_time {i : Player} {R : Pref} (h : IsDiscounting i 1 R) :
    ¬ PrintedAxioms i R := by
  intro hA
  have := (hA.time (part i 1) 0 1 (by rw [share_part]; norm_num) one_pos).2
  exact this ((h.agree_iff one_ne_zero _ _ _ _).2 (by simp))

/-! ## 6. The Theorem applied to concrete games -/

/-- The Theorem applies to discounting factors 1/2 and 1/2, so its hypotheses can hold
together. The unique perfect equilibrium partition gives player 1 two thirds of the pie. -/
theorem main_theorem_half :
    Conclusion (fun i => discountPref i (1 / 2)) ∧
      ∀ s, s ∈ PEP (fun i => discountPref i (1 / 2)) .row ↔ (s : ℝ) = 2 / 3 := by
  have h := fun i => discountPref_isDiscounting i (δ := 1 / 2) (by norm_num)
  refine ⟨main_theorem fun i => (h i).axioms (by norm_num) (by norm_num), fun s => ?_⟩
  rw [conclusion2 (h .row) (h .col) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (.inl (by norm_num))]
  norm_num

/-- The Theorem also applies to the bargaining costs 1/10 and 1/5 of the paper's §3 example,
where player 1 takes the whole pie. -/
theorem main_theorem_costs {R : Player → Pref} (h₁ : IsFixedCost .row (1 / 10) (R .row))
    (h₂ : IsFixedCost .col (1 / 5) (R .col)) :
    Conclusion R ∧ ∀ s, s ∈ PEP R .row ↔ s = 1 :=
  ⟨main_theorem fun i => by
      cases i
      exacts [h₁.axioms (by norm_num), h₂.axioms (by norm_num)],
    conclusion1_lt h₁ h₂ (by norm_num) (by norm_num)⟩

/-- The example of §3: with costs 1/10 and 1/5, the Nash equilibrium that splits the pie
equally is not a perfect equilibrium.

Reference: Rubinstein, *Perfect Equilibrium in a Bargaining Model* (1982), §3, Example. -/
theorem half_not_perfect {R : Player → Pref} (h₁ : IsFixedCost .row (1 / 10) (R .row))
    (h₂ : IsFixedCost .col (1 / 5) (R .col)) {m : S} (hm : (m : ℝ) = 1 / 2) :
    ¬ IsPerfect R .row (stationary .row m m) (stationary .col m m) := by
  intro h
  have := ((main_theorem_costs h₁ h₂).2 m).1 ⟨_, _, h, 1, outcome_stationary .row le_rfl⟩
  rw [this] at hm
  norm_num at hm

/-- With both bargaining costs equal to 1/10 there is a perfect equilibrium that wastes a
period: agreement comes in period 2. -/
theorem delayed_agreement_tenth :
    ∃ p q s, IsPerfect (fun i => costPref i (1 / 10)) .row p q ∧
      outcome p q = .agree s 2 := by
  let ε : S → S := fun x => ⟨max 0 (x - 1 / 10), le_max_left _ _,
    max_le zero_le_one (by linarith [x.2.2])⟩
  obtain ⟨p, q, h, ho⟩ := delayed_agreement (R := fun i => costPref i (1 / 10)) (c := 1 / 10)
    (by norm_num) (costPref_isFixedCost _ _) (costPref_isFixedCost _ _) (ε := ε) (x₀ := 1)
    (fun x => le_rfl) (fun x => Subtype.coe_le_coe.1
      (max_le_max le_rfl (by linarith [x.2.2, show ((1 : S) : ℝ) = 1 from rfl])))
    (le_trans (by norm_num) (le_max_right (0 : ℝ) (1 - 1 / 10)))
  exact ⟨p, q, _, h, ho⟩

end

end Rub82
