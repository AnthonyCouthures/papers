import GameTheoryLib.NormalForm.Correlated
import GameTheoryLib.NormalForm.ZeroSum.MixedStrategy
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Aumann (1987): correlated equilibrium as an expression of Bayesian rationality

R. J. Aumann, *Correlated Equilibrium as an Expression of Bayesian Rationality*,
Econometrica 55(1), 1–18, 1987.

A state of the world fixes everything that players may be uncertain about, their own
actions included. If every player has the same prior and maximizes expected payoff given
their information at every state, then the law of the action profile is a correlated
equilibrium distribution (`mainTheorem`). Every correlated equilibrium distribution
arises in this way (`converse`).

* §2: Definition 2.1 (`IsCE`), Proposition 2.3 (`proposition_2_3`).
* §3: information systems, Bayes rationality, the Main Theorem.
* §4(d), (g), (h): the converse, the 1974 definition, common knowledge of rationality.
* §5: distinct priors, the game of Figures 6 and 7, and a counterexample to footnote 14.

The game is GameTheoryLib's `StrategicGame N ℝ`, where a higher payoff is better. A finite
probability space is a finitely supported law `StdSimplex ℝ Ω`.
-/

namespace Aum87

open GameTheoryLib GameTheoryLib.StrategicGame GameTheoryLib.MathlibExtras Convexity

variable {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ} {Ω F X : Type*}

/-! ## Section 2: correlated equilibrium -/

/-- Section 5: a *subjective correlated equilibrium*. Player `i` evaluates the correlated
strategy tuple `f : F → S` with their own law `p i`, and no deviation `g` that is a
function of the suggestion `f γ i` raises their expected payoff. -/
def IsSubjectiveCE (p : N → StdSimplex ℝ F) (f : F → G.Profile) : Prop :=
  ∀ i (g : F → G.strategy i), (∃ φ : G.strategy i → G.strategy i, ∀ γ, g γ = φ (f γ i)) →
    ((p i).iConvexComb fun γ => G.payoff (deviate (f γ) i (g γ)) i) ≤
      (p i).iConvexComb fun γ => G.payoff (f γ) i

/-- Definition 2.1: a *correlated equilibrium* is a tuple `f : F → S` on a single
probability space `(F, p)` such that `E hⁱ(f) ≥ E hⁱ(f⁻ⁱ, gⁱ)` for each player `i` and
each `gⁱ` that is a function of `fⁱ`. -/
def IsCE (p : StdSimplex ℝ F) (f : F → G.Profile) : Prop := IsSubjectiveCE (fun _ => p) f

/-- A *correlated equilibrium distribution* is the law of some correlated equilibrium
defined on a finite probability space. -/
def IsCEDistribution (G : StrategicGame N ℝ) (μ : StdSimplex ℝ G.Profile) : Prop :=
  ∃ (n : ℕ) (p : StdSimplex ℝ (Fin n)) (f : Fin n → G.Profile), IsCE p f ∧ p.map f = μ

/-- Whether `f` is a correlated equilibrium depends only on its law, and the condition on
the law is GameTheoryLib's `StrategicGame.IsCorrelatedEquilibrium`. -/
theorem isCE_iff (p : StdSimplex ℝ F) (f : F → G.Profile) :
    IsCE p f ↔ G.IsCorrelatedEquilibrium (p.map f) := by
  simp only [IsCE, IsSubjectiveCE, IsCorrelatedEquilibrium, IsApproxCE, add_zero, iConvexComb_map]
  constructor
  · exact fun h i φ => h i (fun γ => φ (f γ i)) ⟨φ, fun _ => rfl⟩
  · rintro h i g ⟨φ, hφ⟩
    simpa only [hφ] using h i φ

/-- A finitely supported law is the image of a law on `Fin n` that charges every point. -/
theorem exists_fin_map_eq (μ : StdSimplex ℝ X) :
    ∃ (n : ℕ) (p : StdSimplex ℝ (Fin n)) (f : Fin n → X),
      (∀ k, 0 < p.weights k) ∧ p.map f = μ := by
  classical
  let e := μ.weights.support.equivFin.symm
  have hsum (g : X → ℝ) : ∑ k, g (e k) = ∑ x ∈ μ.weights.support, g x :=
    (e.sum_comp fun x : μ.weights.support => g x).trans (Finset.sum_coe_sort _ g)
  refine ⟨_, ⟨Finsupp.equivFunOnFinite.symm fun k => μ.weights (e k),
    fun k => μ.weights_nonneg _, ?_⟩, fun k => e k, fun k => ?_, ?_⟩
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact (hsum _).trans μ.total
  · exact (μ.weights_nonneg _).lt_of_ne (Finsupp.mem_support_iff.mp (e k).2).symm
  · ext x
    have h := iConvexComb_ite (StdSimplex.map (fun k => (e k : X))
      ⟨Finsupp.equivFunOnFinite.symm fun k => μ.weights (e k), fun k => μ.weights_nonneg _, by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        exact (hsum _).trans μ.total⟩) x (1 : ℝ)
    rw [mul_one] at h
    rw [← h, iConvexComb_map, iConvexComb_eq_univ_sum]
    refine (hsum fun y => μ.weights y * if y = x then 1 else 0).trans ?_
    simp +contextual [eq_comm]

/-- The paper's notion of distribution agrees with GameTheoryLib's correlated equilibrium. -/
theorem isCEDistribution_iff (μ : StdSimplex ℝ G.Profile) :
    IsCEDistribution G μ ↔ G.IsCorrelatedEquilibrium μ := by
  constructor
  · rintro ⟨n, p, f, h, rfl⟩
    exact (isCE_iff p f).mp h
  · intro h
    obtain ⟨n, p, f, -, rfl⟩ := exists_fin_map_eq μ
    exact ⟨n, p, f, (isCE_iff p f).mpr h, rfl⟩

/-- Proposition 2.3: a joint law `(p_jk)` on the action pairs of a finite two-person game is
a correlated equilibrium distribution iff the linear inequalities (2.4) and (2.5) hold. -/
theorem proposition_2_3 {A B : Type u} [Fintype A] [Fintype B] (H : TwoPlayerGame A B ℝ)
    (p : StdSimplex ℝ (A × B)) :
    IsCEDistribution H.toStrategicGame (p.map fun z => H.profile z.1 z.2) ↔
      (∀ j q, 0 ≤ ∑ k, (H.payoff₁ j k - H.payoff₁ q k) * p.weights (j, k)) ∧
      (∀ k r, 0 ≤ ∑ j, (H.payoff₂ j k - H.payoff₂ j r) * p.weights (j, k)) := by
  classical
  rw [isCEDistribution_iff, isCorrelatedEquilibrium_iff]
  have hr (j q : A) : (p.map fun z => H.profile z.1 z.2).iConvexComb
      ({s : H.toStrategicGame.Profile | s .row = j}.indicator fun s =>
        H.toStrategicGame.payoff s .row -
          H.toStrategicGame.payoff (deviate s .row q) .row) =
      ∑ k, (H.payoff₁ j k - H.payoff₁ q k) * p.weights (j, k) := by
    rw [iConvexComb_map, iConvexComb_eq_univ_sum, Fintype.sum_prod_type,
      Fintype.sum_eq_single j]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Set.indicator_of_mem (show H.profile j k .row = j from rfl), mul_comm,
        TwoPlayerGame.deviate_row]
      rfl
    · intro j' hj
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Set.indicator_of_notMem (show ¬ H.profile j' k .row = j from hj), mul_zero]
  have hc (k r : B) : (p.map fun z => H.profile z.1 z.2).iConvexComb
      ({s : H.toStrategicGame.Profile | s .col = k}.indicator fun s =>
        H.toStrategicGame.payoff s .col -
          H.toStrategicGame.payoff (deviate s .col r) .col) =
      ∑ j, (H.payoff₂ j k - H.payoff₂ j r) * p.weights (j, k) := by
    rw [iConvexComb_map, iConvexComb_eq_univ_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_eq_single k]
    · rw [Set.indicator_of_mem (show H.profile j k .col = k from rfl), mul_comm,
        TwoPlayerGame.deviate_col]
      rfl
    · intro k' hk
      rw [Set.indicator_of_notMem (show ¬ H.profile j k' .col = k from hk), mul_zero]
  constructor
  · exact fun h => ⟨fun j q => (h .row j q).trans_eq (hr j q),
      fun k r => (h .col k r).trans_eq (hc k r)⟩
  · rintro ⟨h₁, h₂⟩ i a b
    cases i
    · exact (h₁ a b).trans_eq (hr a b).symm
    · exact (h₂ a b).trans_eq (hc a b).symm

/-! ## Section 3: Bayesian rationality -/

/-- The informational model of Section 3 over a set `Ω` of states of the world: a prior
`pⁱ`, an information partition `𝒫ⁱ` (as an equivalence relation) and an action function
`sⁱ` for each player `i`. Players know their own action, so `sⁱ` is constant on the
elements of `𝒫ⁱ`. The priors may differ, see `HasCommonPrior`. -/
structure InformationSystem (G : StrategicGame N ℝ) (Ω : Type*) where
  /-- The prior `pⁱ` of each player. -/
  prior : N → StdSimplex ℝ Ω
  /-- The information partition `𝒫ⁱ` of each player. -/
  partition : N → Setoid Ω
  /-- The action profile `s(ω)` chosen at each state. -/
  action : Ω → G.Profile
  /-- `sⁱ` is measurable with respect to `𝒫ⁱ`. -/
  action_measurable : ∀ i ω ω', (partition i).r ω ω' → action ω i = action ω' i

namespace InformationSystem

variable (I : InformationSystem G Ω)

/-- The element of the partition `𝒫ⁱ` that contains `ω`. -/
def cell (i : N) (ω : Ω) : Set Ω := {ω' | (I.partition i).r ω ω'}

/-- The conditional expectation `E(x | 𝒫ⁱ)(ω)` under player `i`'s prior. It carries no
information when the cell of `ω` has prior probability zero. -/
noncomputable def condExp (i : N) (x : Ω → ℝ) (ω : Ω) : ℝ :=
  (condOn (I.prior i) (I.cell i ω)).iConvexComb x

/-- Player `i` is *Bayes rational* at `ω` if no action `a` has a higher expected payoff than
the action chosen at `ω`, given the information at `ω`. Conditional expectations given an
event of probability zero are undefined, so nothing is required there. -/
def IsRationalAt (i : N) (ω : Ω) : Prop :=
  0 < eventWeight (I.prior i) (I.cell i ω) → ∀ a : G.strategy i,
    I.condExp i (fun ω' => G.payoff (deviate (I.action ω') i a) i) ω ≤
      I.condExp i (fun ω' => G.payoff (I.action ω') i) ω

/-- Each player is Bayes rational at each state of the world. -/
def IsRational : Prop := ∀ i ω, I.IsRationalAt i ω

/-- The Common Prior Assumption: all priors equal `p`. -/
def HasCommonPrior (p : StdSimplex ℝ Ω) : Prop := ∀ i, I.prior i = p

/-- A function is measurable for player `i` if it is constant on the cells of `𝒫ⁱ`. -/
def IsMeasurable (i : N) (g : Ω → X) : Prop := ∀ ω ω', (I.partition i).r ω ω' → g ω = g ω'

/-- The element that contains `ω` of the finest partition coarser than every `𝒫ⁱ`
(the meet `⋀ 𝒫ⁱ` in the paper's order). -/
def publicCell (ω : Ω) : Set Ω := {ω' | (⨆ i, I.partition i).r ω ω'}

/-- The event `E` is *common knowledge* at `ω` if it contains the element of the meet of the
information partitions that contains `ω`.

Reference: Aumann, *Agreeing to Disagree* (1976), formal definition of common knowledge. -/
def IsCommonKnowledgeAt (E : Set Ω) (ω : Ω) : Prop := I.publicCell ω ⊆ E

end InformationSystem

/-! ### A concrete information system (Figures 4 and 5)

Stated before any proof about information systems, so that the definitions are tested on a
real case. `chicken_isRational` and `chicken_mainTheorem` below complete the check. -/

/-- The game "chicken" of Figure 4. Action `0` is top or left, action `1` bottom or right. -/
def chicken : TwoPlayerGame (Fin 2) (Fin 2) ℝ where
  payoff₁ := ![![6, 2], ![7, 0]]
  payoff₂ := ![![6, 7], ![2, 0]]

/-- Three equally likely states, with action pairs (top, left), (top, right) and
(bottom, left). Player 1 cannot distinguish the first two states, and player 2 cannot
distinguish the first from the third. -/
noncomputable def chickenSystem : InformationSystem chicken.toStrategicGame (Fin 3) where
  prior _ := .barycenter
  partition
    | .row => Setoid.ker ![(0 : Fin 2), 0, 1]
    | .col => Setoid.ker ![(0 : Fin 2), 1, 0]
  action ω := chicken.profile (![0, 0, 1] ω) (![0, 1, 0] ω)
  action_measurable i _ _ h := by cases i <;> exact h

example : chickenSystem.HasCommonPrior .barycenter := fun _ => rfl

example : chickenSystem.cell .row 0 = {0, 1} := by
  ext ω
  change ![(0 : Fin 2), 0, 1] 0 = ![(0 : Fin 2), 0, 1] ω ↔ ω = 0 ∨ ω = 1
  fin_cases ω <;> decide

/-! ### Rationality at every state is ex ante optimality -/

/-- A quantity whose integral over each cell of a partition is nonnegative has nonnegative
expectation. This is the summation over `P ∈ 𝒫ⁱ` in the paper's proof. -/
theorem iConvexComb_nonneg_of_cells (p : StdSimplex ℝ Ω) (r : Setoid Ω) (x : Ω → ℝ)
    (h : ∀ ω, 0 ≤ p.iConvexComb ({ω' | r.r ω ω'}.indicator x)) : 0 ≤ p.iConvexComb x := by
  classical
  rw [iConvexComb_eq_sum, Finsupp.sum, ← Finset.sum_fiberwise_of_maps_to
    (g := fun ω => (Quotient.mk r ω)) (fun ω hω => Finset.mem_image_of_mem _ hω)]
  refine Finset.sum_nonneg fun c hc => ?_
  obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp hc
  have hω := h ω
  rw [iConvexComb_indicator] at hω
  refine hω.trans_eq (Finset.sum_congr (Finset.filter_congr fun ω' _ => ?_) fun _ _ => rfl)
  exact ⟨fun h => Quotient.sound (r.symm h), fun h => r.symm (Quotient.exact h)⟩

/-- The probability of an event is nonnegative. -/
theorem eventWeight_nonneg (p : StdSimplex ℝ Ω) (s : Set Ω) : 0 ≤ eventWeight p s := by
  rw [eventWeight, ← iConvexComb_const p (0 : ℝ)]
  exact iConvexComb_mono fun ω _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω

namespace InformationSystem

variable (I : InformationSystem G Ω)

/-- Bayes rationality at `ω`, multiplied by the probability of player `i`'s cell. -/
theorem isRationalAt_iff (i : N) (ω : Ω) :
    I.IsRationalAt i ω ↔ ∀ a : G.strategy i,
      0 ≤ (I.prior i).iConvexComb ((I.cell i ω).indicator fun ω' =>
        G.payoff (I.action ω') i - G.payoff (deviate (I.action ω') i a) i) := by
  have he (a : G.strategy i) := eventWeight_mul_iConvexComb_condOn (I.prior i) (I.cell i ω)
    fun ω' => G.payoff (I.action ω') i - G.payoff (deviate (I.action ω') i a) i
  simp only [iConvexComb_sub] at he
  simp only [← he, IsRationalAt, condExp]
  constructor
  · intro h a
    rcases (eventWeight_nonneg (I.prior i) (I.cell i ω)).eq_or_lt with h₀ | h₀
    · rw [← h₀, zero_mul]
    · exact mul_nonneg h₀.le (sub_nonneg.mpr (h h₀ a))
  · exact fun h h₀ a => sub_nonneg.mp (nonneg_of_mul_nonneg_right (h a) h₀)

/-- Players are Bayes rational at every state iff no player has a profitable deviation
among all functions of their information. The forward direction is the argument of the
paper's proof, and the equivalence is what §4(d) and §4(g) use. -/
theorem isRational_iff_exAnte :
    I.IsRational ↔ ∀ i (g : Ω → G.strategy i), I.IsMeasurable i g →
      ((I.prior i).iConvexComb fun ω => G.payoff (deviate (I.action ω) i (g ω)) i) ≤
        (I.prior i).iConvexComb fun ω => G.payoff (I.action ω) i := by
  classical
  constructor
  · intro h i g hg
    rw [← sub_nonneg, ← iConvexComb_sub]
    refine iConvexComb_nonneg_of_cells _ (I.partition i) _ fun ω => ?_
    refine ((I.isRationalAt_iff i ω).mp (h i ω) (g ω)).trans_eq (iConvexComb_congr fun ω' _ => ?_)
    by_cases hω : (I.partition i).r ω ω'
    · rw [Set.indicator_of_mem (show ω' ∈ I.cell i ω from hω), Set.indicator_of_mem hω,
        hg ω ω' hω]
    · rw [Set.indicator_of_notMem (show ω' ∉ I.cell i ω from hω), Set.indicator_of_notMem hω]
  · intro h i ω
    refine (I.isRationalAt_iff i ω).mpr fun a => ?_
    have hm : I.IsMeasurable i fun ω' => if (I.partition i).r ω ω' then a else I.action ω' i := by
      intro ω₁ ω₂ h₁₂
      have hiff : (I.partition i).r ω ω₁ ↔ (I.partition i).r ω ω₂ :=
        ⟨fun h => (I.partition i).trans h h₁₂,
          fun h => (I.partition i).trans h ((I.partition i).symm h₁₂)⟩
      simp only [hiff, I.action_measurable i ω₁ ω₂ h₁₂]
    have h₁ := h i _ hm
    rw [← sub_nonneg, ← iConvexComb_sub] at h₁
    refine h₁.trans_eq (iConvexComb_congr fun ω' _ => ?_)
    by_cases hω : (I.partition i).r ω ω'
    · rw [Set.indicator_of_mem (show ω' ∈ I.cell i ω from hω), ite_eq_left hω]
    · rw [Set.indicator_of_notMem (show ω' ∉ I.cell i ω from hω), ite_eq_right hω, deviate_eq_self,
        sub_self]

end InformationSystem

/-! ### The Main Theorem -/

/-- Section 5, the Main Theorem without the Common Prior Assumption: if each player is Bayes
rational at each state, then the action profile is a subjective correlated equilibrium. -/
theorem mainTheorem_subjective (I : InformationSystem G Ω) (h : I.IsRational) :
    IsSubjectiveCE I.prior I.action := by
  rintro i g ⟨φ, hφ⟩
  refine I.isRational_iff_exAnte.mp h i g fun ω ω' hω => ?_
  rw [hφ, hφ, I.action_measurable i ω ω' hω]

/-- **Main Theorem.** Under a common prior `p`, if each player is Bayes rational at each
state of the world, then the distribution of the action profile `s` is a correlated
equilibrium distribution.

Reference: Aumann, *Correlated Equilibrium as an Expression of Bayesian Rationality* (1987),
Section 3, Main Theorem. -/
theorem mainTheorem (I : InformationSystem G Ω) {p : StdSimplex ℝ Ω}
    (hp : I.HasCommonPrior p) (h : I.IsRational) : IsCEDistribution G (p.map I.action) := by
  rw [isCEDistribution_iff, ← isCE_iff, IsCE, ← funext hp]
  exact mainTheorem_subjective I h

/-! ## Section 4: discussion -/

/-- §4(d): the information system given by a correlated strategy tuple. Player `i` learns
only the suggestion `fⁱ`, so `𝒫ⁱ` is the partition generated by `fⁱ`. -/
def ofTuple (p : N → StdSimplex ℝ F) (f : F → G.Profile) : InformationSystem G F where
  prior := p
  partition i := Setoid.ker fun γ => f γ i
  action := f
  action_measurable _ _ _ h := h

/-- §4(d): when information is generated by the suggestions, Bayes rationality at every
state restates condition (2.2), with or without a common prior. -/
theorem ofTuple_isRational_iff (p : N → StdSimplex ℝ F) (f : F → G.Profile) :
    (ofTuple p f).IsRational ↔ IsSubjectiveCE p f := by
  classical
  refine ⟨mainTheorem_subjective (ofTuple p f), fun h => ?_⟩
  refine (ofTuple p f).isRational_iff_exAnte.mpr fun i g hg => h i g ?_
  refine ⟨fun a => if ha : ∃ γ, f γ i = a then g ha.choose else a, fun γ => ?_⟩
  have ha : ∃ γ', f γ' i = f γ i := ⟨γ, rfl⟩
  refine (hg γ _ ha.choose_spec.symm).trans ?_
  change _ = dite _ _ _
  rw [dite_eq_left ha]

/-- **Converse** (§4(d)). Every correlated equilibrium distribution is the action law of an
information system with finitely many states and a common prior in which each player is
Bayes rational at each state. Every state can be given positive probability, so all the
conditional expectations are well defined. -/
theorem converse {μ : StdSimplex ℝ G.Profile} (h : IsCEDistribution G μ) :
    ∃ (n : ℕ) (I : InformationSystem G (Fin n)) (p : StdSimplex ℝ (Fin n)),
      I.HasCommonPrior p ∧ (∀ ω, 0 < p.weights ω) ∧ I.IsRational ∧ p.map I.action = μ := by
  rw [isCEDistribution_iff] at h
  obtain ⟨n, p, f, hpos, rfl⟩ := exists_fin_map_eq μ
  exact ⟨n, ofTuple (fun _ => p) f, p, fun _ => rfl, hpos,
    (ofTuple_isRational_iff _ f).mpr ((isCE_iff p f).mpr h), rfl⟩

/-- §4(d), both directions: the correlated equilibrium distributions are exactly the action
laws of finite information systems with a common prior and Bayes rational players. -/
theorem isCEDistribution_iff_exists_informationSystem (μ : StdSimplex ℝ G.Profile) :
    IsCEDistribution G μ ↔
      ∃ (n : ℕ) (I : InformationSystem G (Fin n)) (p : StdSimplex ℝ (Fin n)),
        I.HasCommonPrior p ∧ I.IsRational ∧ p.map I.action = μ := by
  constructor
  · intro h
    obtain ⟨n, I, p, hp, -, hr, hμ⟩ := converse h
    exact ⟨n, I, p, hp, hr, hμ⟩
  · rintro ⟨n, I, p, hp, hr, rfl⟩
    exact mainTheorem I hp hr

/-- §4(g), the 1974 definition: each player `i` has an information partition `J i` of the
randomizing device, knows their own action `fⁱ`, and may deviate to any `J i`-measurable
action function. -/
def IsCE1974 (p : StdSimplex ℝ F) (J : N → Setoid F) (f : F → G.Profile) : Prop :=
  (∀ i γ γ', (J i).r γ γ' → f γ i = f γ' i) ∧
  ∀ i (g : F → G.strategy i), (∀ γ γ', (J i).r γ γ' → g γ = g γ') →
    (p.iConvexComb fun γ => G.payoff (deviate (f γ) i (g γ)) i) ≤
      p.iConvexComb fun γ => G.payoff (f γ) i

/-- §4(g): when the partitions can vary, the 1974 definition and Definition 2.1 give the
same correlated equilibrium distributions. -/
theorem isCEDistribution_iff_1974 (μ : StdSimplex ℝ G.Profile) :
    IsCEDistribution G μ ↔
      ∃ (n : ℕ) (p : StdSimplex ℝ (Fin n)) (J : N → Setoid (Fin n)) (f : Fin n → G.Profile),
        IsCE1974 p J f ∧ p.map f = μ := by
  constructor
  · rintro ⟨n, p, f, h, rfl⟩
    exact ⟨n, p, (ofTuple (fun _ => p) f).partition, f, ⟨fun _ _ _ h => h,
      (ofTuple (fun _ => p) f).isRational_iff_exAnte.mp ((ofTuple_isRational_iff _ f).mpr h)⟩, rfl⟩
  · rintro ⟨n, p, J, f, ⟨hf, h⟩, rfl⟩
    exact mainTheorem ⟨fun _ => p, J, f, hf⟩ (fun _ => rfl)
      ((InformationSystem.isRational_iff_exAnte _).mpr h)

/-- **Common knowledge of rationality** (Introduction and §4(h)). If at a state `ω` of
positive prior probability it is common knowledge that all players are Bayes rational, then
the action law conditional on what is commonly known at `ω` is a correlated equilibrium
distribution. Players may be irrational at states outside that event. -/
theorem mainTheorem_commonKnowledge (I : InformationSystem G Ω) {p : StdSimplex ℝ Ω}
    (hp : I.HasCommonPrior p) {ω : Ω} (hω : 0 < p.weights ω)
    (h : I.IsCommonKnowledgeAt {ω' | ∀ i, I.IsRationalAt i ω'} ω) :
    IsCEDistribution G ((condOn p (I.publicCell ω)).map I.action) := by
  classical
  let E := I.publicCell ω
  have hE : 0 < eventWeight p E := by
    have h₁ : p.weights ω ≤ eventWeight p E := by
      rw [← mul_one (p.weights ω), ← iConvexComb_ite p ω 1, eventWeight]
      refine iConvexComb_mono fun ω' _ => ?_
      split_ifs with h'
      · rw [h', Set.indicator_of_mem (show ω ∈ E from (⨆ i, I.partition i).refl ω)]
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    exact hω.trans_le h₁
  have hle (i : N) {ω₁ ω₂ : Ω} (h₁₂ : (I.partition i).r ω₁ ω₂) : ω₁ ∈ E ↔ ω₂ ∈ E := by
    have h' : (⨆ i, I.partition i).r ω₁ ω₂ := (le_iSup I.partition i) h₁₂
    exact ⟨fun h => (⨆ i, I.partition i).trans h h',
      fun h => (⨆ i, I.partition i).trans h ((⨆ i, I.partition i).symm h')⟩
  let I' : InformationSystem G Ω := { I with prior := fun _ => condOn p E }
  refine mainTheorem I' (fun _ => rfl) fun i ω₁ => (I'.isRationalAt_iff i ω₁).mpr fun a => ?_
  refine nonneg_of_mul_nonneg_right (a := eventWeight p E) ?_ hE
  change 0 ≤ eventWeight p E * (condOn p E).iConvexComb _
  rw [eventWeight_mul_iConvexComb_condOn, Set.indicator_indicator]
  by_cases h₁ : ω₁ ∈ E
  · have hc : E ∩ I'.cell i ω₁ = I.cell i ω₁ :=
      Set.inter_eq_right.mpr fun ω₂ h₂ => (hle i h₂).mp h₁
    rw [hc]
    have hr := (I.isRationalAt_iff i ω₁).mp (h h₁ i) a
    rwa [hp i] at hr
  · have hc : E ∩ I'.cell i ω₁ = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω₂ h₂ => h₁ ((hle i h₂.2).mpr h₂.1)
    rw [hc, Set.indicator_empty, iConvexComb_const]

/-! ## The Main Theorem applied to chicken -/

open Classical in
/-- In a two-person game with finitely many states, Bayes rationality at every state is a
finite list of linear inequalities, one for each state and each alternative action. -/
theorem isRational_of_twoPlayer {A B : Type u} [Fintype Ω] {H : TwoPlayerGame A B ℝ}
    (I : InformationSystem H.toStrategicGame Ω) (r : Ω → A) (c : Ω → B)
    (hrc : ∀ ω, I.action ω = H.profile (r ω) (c ω))
    (h₁ : ∀ ω a, 0 ≤ ∑ ω', if (I.partition .row).r ω ω' then
      (I.prior .row).weights ω' * (H.payoff₁ (r ω') (c ω') - H.payoff₁ a (c ω')) else 0)
    (h₂ : ∀ ω b, 0 ≤ ∑ ω', if (I.partition .col).r ω ω' then
      (I.prior .col).weights ω' * (H.payoff₂ (r ω') (c ω') - H.payoff₂ (r ω') b) else 0) :
    I.IsRational := by
  intro i ω
  refine (I.isRationalAt_iff i ω).mpr fun a => ?_
  rw [iConvexComb_eq_univ_sum]
  cases i
  · refine (h₁ ω a).trans_eq (Finset.sum_congr rfl fun ω' _ => ?_)
    by_cases h : (I.partition .row).r ω ω'
    · rw [ite_eq_left h, Set.indicator_of_mem (show ω' ∈ I.cell .row ω from h), hrc]
      rfl
    · rw [ite_eq_right h, Set.indicator_of_notMem (show ω' ∉ I.cell .row ω from h), mul_zero]
  · refine (h₂ ω a).trans_eq (Finset.sum_congr rfl fun ω' _ => ?_)
    by_cases h : (I.partition .col).r ω ω'
    · rw [ite_eq_left h, Set.indicator_of_mem (show ω' ∈ I.cell .col ω from h), hrc]
      rfl
    · rw [ite_eq_right h, Set.indicator_of_notMem (show ω' ∉ I.cell .col ω from h), mul_zero]

/-- In the three-state model of chicken each player is Bayes rational at each state. -/
theorem chicken_isRational : chickenSystem.IsRational := by
  have hr (ω ω' : Fin 3) : (chickenSystem.partition .row).r ω ω' ↔
      ![(0 : Fin 2), 0, 1] ω = ![(0 : Fin 2), 0, 1] ω' := Iff.rfl
  have hc (ω ω' : Fin 3) : (chickenSystem.partition .col).r ω ω' ↔
      ![(0 : Fin 2), 1, 0] ω = ![(0 : Fin 2), 1, 0] ω' := Iff.rfl
  have hp (i : TwoPlayer) (ω : Fin 3) : (chickenSystem.prior i).weights ω = 1 / 3 := by
    norm_num [chickenSystem, StdSimplex.weights_barycenter_apply]
  refine isRational_of_twoPlayer chickenSystem ![0, 0, 1] ![0, 1, 0] (fun _ => rfl) ?_ ?_
  · intro ω a
    simp only [hr, hp, Fin.sum_univ_three]
    fin_cases ω <;> fin_cases a <;> norm_num [chicken]
  · intro ω b
    simp only [hc, hp, Fin.sum_univ_three]
    fin_cases ω <;> fin_cases b <;> norm_num [chicken]

/-- **Non-vacuity.** The Main Theorem applies to chicken: the distribution of Figure 5 is a
correlated equilibrium distribution. -/
theorem chicken_mainTheorem :
    IsCEDistribution chicken.toStrategicGame
      ((StdSimplex.barycenter : StdSimplex ℝ (Fin 3)).map chickenSystem.action) :=
  mainTheorem chickenSystem (fun _ => rfl) chicken_isRational

/-- Both players expect payoff `5` in the correlated equilibrium of Figure 5. -/
theorem chicken_payoff (i : TwoPlayer) :
    (((StdSimplex.barycenter : StdSimplex ℝ (Fin 3)).map chickenSystem.action).iConvexComb
      fun s => chicken.toStrategicGame.payoff s i) = 5 := by
  rw [iConvexComb_map, iConvexComb_eq_univ_sum, Fin.sum_univ_three]
  simp only [StdSimplex.weights_barycenter_apply]
  cases i
  · change _ * (6 : ℝ) + _ * 2 + _ * 7 = 5
    norm_num
  · change _ * (6 : ℝ) + _ * 7 + _ * 2 = 5
    norm_num

/-! ## Section 5: distinct priors -/

/-- A law on a finite set given by its list of probabilities. -/
noncomputable def lawOf [Fintype X] (w : X → ℝ) (h₀ : ∀ x, 0 ≤ w x) (h₁ : ∑ x, w x = 1) :
    StdSimplex ℝ X where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg := h₀
  total := by rwa [Finsupp.sum_fintype _ _ fun _ => rfl]

@[simp]
theorem lawOf_weights [Fintype X] (w : X → ℝ) (h₀ : ∀ x, 0 ≤ w x) (h₁ : ∑ x, w x = 1) (x : X) :
    (lawOf w h₀ h₁).weights x = w x := rfl

/-- The zero-sum game of Figure 6 (payoffs to the row player). -/
def figure6 : TwoPlayerGame (Fin 3) (Fin 3) ℝ where
  payoff₁ := ![![1, 2, 2], ![-2, 9, -9], ![-2, -9, 9]]
  payoff₂ j k := -(![![1, 2, 2], ![-2, 9, -9], ![-2, -9, 9]] : Fin 3 → Fin 3 → ℝ) j k

/-- The two priors of Figure 7 on the four action pairs that avoid top and left. The row
player believes that matching pairs are twice as likely as the others, and the column
player believes the opposite. -/
noncomputable def figure7Prior : TwoPlayer → StdSimplex ℝ (Fin 2 × Fin 2)
  | .row => lawOf (fun z => if z.1 = z.2 then 1 / 3 else 1 / 6)
      (fun z => by positivity) (by simp [Fintype.sum_prod_type]; norm_num)
  | .col => lawOf (fun z => if z.1 = z.2 then 1 / 6 else 1 / 3)
      (fun z => by positivity) (by simp [Fintype.sum_prod_type]; norm_num)

/-- The action pairs used in Figure 7. -/
def figure7Action (z : Fin 2 × Fin 2) : figure6.toStrategicGame.Profile :=
  figure6.profile z.1.succ z.2.succ

/-- **Figure 7.** With distinct priors the players can be Bayes rational at each state of
the zero-sum game of Figure 6. -/
theorem figure7_isRational : (ofTuple figure7Prior figure7Action).IsRational := by
  have hr (z z' : Fin 2 × Fin 2) : ((ofTuple figure7Prior figure7Action).partition .row).r z z' ↔
      z.1 = z'.1 := (Fin.succ_injective 2).eq_iff
  have hc (z z' : Fin 2 × Fin 2) : ((ofTuple figure7Prior figure7Action).partition .col).r z z' ↔
      z.2 = z'.2 := (Fin.succ_injective 2).eq_iff
  have hp₁ (z : Fin 2 × Fin 2) : ((ofTuple figure7Prior figure7Action).prior .row).weights z =
      if z.1 = z.2 then 1 / 3 else 1 / 6 := rfl
  have hp₂ (z : Fin 2 × Fin 2) : ((ofTuple figure7Prior figure7Action).prior .col).weights z =
      if z.1 = z.2 then 1 / 6 else 1 / 3 := rfl
  refine isRational_of_twoPlayer _ (fun z => z.1.succ) (fun z => z.2.succ) (fun _ => rfl) ?_ ?_
  · rintro ⟨j, k⟩ a
    simp only [hr, hp₁, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases j <;> fin_cases a <;> norm_num [figure6]
  · rintro ⟨j, k⟩ b
    simp only [hc, hp₂, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases k <;> fin_cases b <;> norm_num [figure6]

/-- Figure 7 is a subjective correlated equilibrium. -/
theorem figure7_isSubjectiveCE : IsSubjectiveCE figure7Prior figure7Action :=
  mainTheorem_subjective _ figure7_isRational

/-- Both players expect payoff `3` in Figure 7, each under their own prior. -/
theorem figure7_payoff (i : TwoPlayer) :
    ((figure7Prior i).iConvexComb fun z =>
      figure6.toStrategicGame.payoff (figure7Action z) i) = 3 := by
  rw [iConvexComb_eq_univ_sum, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  cases i
  · change (1 / 3 : ℝ) * 9 + 1 / 6 * (-9) + (1 / 6 * (-9) + 1 / 3 * 9) = 3
    norm_num
  · change (1 / 6 : ℝ) * -9 + 1 / 3 * (- -9) + (1 / 3 * (- -9) + 1 / 6 * -9) = 3
    norm_num

/-- The Common Prior Assumption cannot be dropped from the Main Theorem: in Figure 7 each
player is Bayes rational at each state, and yet neither player's law of the action profile is
a correlated equilibrium distribution. -/
theorem figure7_not_isCEDistribution (i : TwoPlayer) :
    ¬ IsCEDistribution figure6.toStrategicGame ((figure7Prior i).map figure7Action) := by
  rw [isCEDistribution_iff, ← isCE_iff]
  intro h
  cases i
  · have h' := h .col (fun _ => (0 : Fin 3)) ⟨fun _ => (0 : Fin 3), fun _ => rfl⟩
    rw [iConvexComb_eq_univ_sum, iConvexComb_eq_univ_sum, Fintype.sum_prod_type,
      Fintype.sum_prod_type] at h'
    simp only [Fin.sum_univ_two] at h'
    change (1 / 3 : ℝ) * (- -2) + 1 / 6 * (- -2) + (1 / 6 * (- -2) + 1 / 3 * (- -2)) ≤
      1 / 3 * -9 + 1 / 6 * (- -9) + (1 / 6 * (- -9) + 1 / 3 * -9) at h'
    norm_num at h'
  · have h' := h .row (fun _ => (0 : Fin 3)) ⟨fun _ => (0 : Fin 3), fun _ => rfl⟩
    rw [iConvexComb_eq_univ_sum, iConvexComb_eq_univ_sum, Fintype.sum_prod_type,
      Fintype.sum_prod_type] at h'
    simp only [Fin.sum_univ_two] at h'
    change (1 / 6 : ℝ) * 2 + 1 / 3 * 2 + (1 / 3 * 2 + 1 / 6 * 2) ≤
      1 / 6 * 9 + 1 / 3 * (-9) + (1 / 3 * (-9) + 1 / 6 * 9) at h'
    norm_num at h'

/-! ### Footnote 14 -/

/-- Payoffs to the row player (the maximizer) in a `4 × 4` zero-sum game with value `0`.
The first two rows are optimal together iff each has probability at least `1/3`, and the same
holds for the first two columns. The last two rows and columns enforce these bounds. -/
def footnote14Matrix : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, -1, 2], ![0, 0, 2, -1], ![1, -2, 0, 0], ![-2, 1, 0, 0]]

/-- The zero-sum game with payoff matrix `footnote14Matrix`. In GameTheoryLib's cost form the
row player minimizes the cost `-M j k`, so they maximize `M j k`. -/
def footnote14Game : ZeroSumGame (Fin 4) (Fin 4) ℝ := ⟨fun j k => -footnote14Matrix j k⟩

/-- Probability `1/3` on each of the pairs `(0,0)`, `(1,1)` and `1/6` on `(0,1)`, `(1,0)`. -/
noncomputable def footnote14Law : StdSimplex ℝ (Fin 4 × Fin 4) :=
  lawOf (fun z => (![![1 / 3, 1 / 6, 0, 0], ![1 / 6, 1 / 3, 0, 0], 0, 0] :
      Fin 4 → Fin 4 → ℝ) z.1 z.2)
    (fun z => by obtain ⟨j, k⟩ := z; fin_cases j <;> fin_cases k <;> norm_num)
    (by simp [Fintype.sum_prod_type, Fin.sum_univ_four]; norm_num)

/-- `footnote14Law` is a correlated equilibrium distribution. -/
theorem footnote14_isCEDistribution :
    IsCEDistribution footnote14Game.toStrategicGame
      (footnote14Law.map fun z => footnote14Game.toTwoPlayerGame.profile z.1 z.2) := by
  refine (proposition_2_3 _ _).mpr ⟨fun j q => ?_, fun k r => ?_⟩
  · simp only [Fin.sum_univ_four, footnote14Law, lawOf_weights]
    fin_cases j <;> fin_cases q <;>
      norm_num [ZeroSumGame.toTwoPlayerGame, footnote14Game, footnote14Matrix]
  · simp only [Fin.sum_univ_four, footnote14Law, lawOf_weights]
    fin_cases k <;> fin_cases r <;>
      norm_num [ZeroSumGame.toTwoPlayerGame, footnote14Game, footnote14Matrix]

/-- Optimal strategies `(x, y)` in this game agree on the first two actions with probability
at most `5/9`. -/
theorem footnote14_agreement_le {x y : MixedStrategy (Fin 4)}
    (h : footnote14Game.mixedExtension.IsSaddlePoint x y) :
    x.weights 0 * y.weights 0 + x.weights 1 * y.weights 1 ≤ 5 / 9 := by
  have hs (j k : Fin 4) :
      ∑ l, y.weights l * footnote14Matrix j l ≤ ∑ i, x.weights i * footnote14Matrix i k := by
    have hjk := h (.single j) (.single k)
    simp only [ZeroSumGame.mixedExtension_cost, ZeroSumGame.expectedCost,
      iConvexComb_single] at hjk
    simpa only [iConvexComb_eq_univ_sum, footnote14Game, mul_neg, Finset.sum_neg_distrib,
      neg_le_neg_iff] using hjk
  simp only [Fin.sum_univ_four] at hs
  have hx := x.total_of_fintype
  have hy := y.total_of_fintype
  rw [Fin.sum_univ_four] at hx hy
  have x₂ := x.weights_nonneg 2
  have x₃ := x.weights_nonneg 3
  have y₂ := y.weights_nonneg 2
  have y₃ := y.weights_nonneg 3
  have h₀₀ := hs 0 0
  have h₁₁ := hs 1 1
  have h₀₂ := hs 0 2
  have h₀₃ := hs 0 3
  have h₂₀ := hs 2 0
  have h₃₀ := hs 3 0
  norm_num [footnote14Matrix] at h₀₀ h₁₁ h₀₂ h₀₃ h₂₀ h₃₀
  -- The last two actions of each player are unused.
  have ex₂ : x.weights 2 = 0 := by linarith
  have ex₃ : x.weights 3 = 0 := by linarith
  have ey₂ : y.weights 2 = 0 := by linarith
  have ey₃ : y.weights 3 = 0 := by linarith
  rw [ex₂, ex₃] at hx h₂₀ h₃₀
  rw [ey₂, ey₃] at hy h₀₂ h₀₃
  have ex₁ : x.weights 1 = 1 - x.weights 0 := by linarith
  have ey₁ : y.weights 1 = 1 - y.weights 0 := by linarith
  rw [ex₁] at h₀₂ h₀₃ ⊢
  rw [ey₁] at h₂₀ h₃₀ ⊢
  have a₁ : 0 ≤ x.weights 0 - 1 / 3 := by linarith
  have a₂ : 0 ≤ 2 / 3 - x.weights 0 := by linarith
  have b₁ : 0 ≤ y.weights 0 - 1 / 3 := by linarith
  have b₂ : 0 ≤ 2 / 3 - y.weights 0 := by linarith
  nlinarith [mul_nonneg a₁ b₂, mul_nonneg a₂ b₁]

/-- **Counterexample to footnote 14.** The footnote says that in a two-person zero-sum game
every correlated equilibrium is a convex combination of pairs of optimal strategies. The
correlated equilibrium distribution `footnote14Law` is not a mixture
`∑ₜ wₜ · (xₜ ⊗ yₜ)` of products of optimal strategies. -/
theorem footnote14_counterexample :
    ¬ ∃ (T : Type) (w : StdSimplex ℝ T) (x y : T → MixedStrategy (Fin 4)),
      (∀ t, footnote14Game.mixedExtension.IsSaddlePoint (x t) (y t)) ∧
      ∀ j k, footnote14Law.weights (j, k) =
        w.iConvexComb fun t => (x t).weights j * (y t).weights k := by
  rintro ⟨T, w, x, y, h, he⟩
  have hle : (w.iConvexComb fun t => (x t).weights 0 * (y t).weights 0 +
      (x t).weights 1 * (y t).weights 1) ≤ 5 / 9 :=
    (iConvexComb_mono fun t _ => footnote14_agreement_le (h t)).trans_eq (iConvexComb_const w _)
  rw [iConvexComb_add, ← he, ← he] at hle
  norm_num [footnote14Law] at hle

/-- **What remains true in footnote 14.** Take a two-person zero-sum game with an optimal pair
`(x, y)` and value `v`, in GameTheoryLib's cost form (the row player pays `cost j k`). In a
correlated equilibrium distribution `(p_jk)`, the law of `k` conditional on any suggestion `j`
is an optimal strategy of the column player, and the law of `j` conditional on any `k` is an
optimal strategy of the row player. Both statements are multiplied by the probability of the
suggestion. -/
theorem footnote14_corrected {A B : Type u} [Fintype A] [Fintype B] (Z : ZeroSumGame A B ℝ)
    {x : MixedStrategy A} {y : MixedStrategy B} (h : Z.mixedExtension.IsSaddlePoint x y)
    {p : StdSimplex ℝ (A × B)}
    (hp : IsCEDistribution Z.toStrategicGame
      (p.map fun z => Z.toTwoPlayerGame.profile z.1 z.2)) :
    (∀ j q, Z.expectedCost x y * ∑ k, p.weights (j, k) ≤ ∑ k, Z.cost q k * p.weights (j, k)) ∧
    (∀ k r, ∑ j, Z.cost j r * p.weights (j, k) ≤ Z.expectedCost x y * ∑ j, p.weights (j, k)) := by
  obtain ⟨h₁, h₂⟩ := (proposition_2_3 _ _).mp hp
  set v := Z.expectedCost x y with hv
  -- Obedience: the suggested action is a best reply to the conditional law.
  have hrow (j q : A) :
      ∑ k, Z.cost j k * p.weights (j, k) ≤ ∑ k, Z.cost q k * p.weights (j, k) := by
    have h' := h₁ j q
    simp only [ZeroSumGame.toTwoPlayerGame, sub_mul, neg_mul, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib] at h'
    linarith
  have hcol (k r : B) :
      ∑ j, Z.cost j r * p.weights (j, k) ≤ ∑ j, Z.cost j k * p.weights (j, k) := by
    have h' := h₂ k r
    simp only [ZeroSumGame.toTwoPlayerGame, sub_mul, Finset.sum_sub_distrib] at h'
    linarith
  have hx (k : B) : ∑ j, x.weights j * Z.cost j k ≤ v := by
    have h' : Z.expectedCost x (.single k) ≤ v := h x (.single k)
    have he : Z.expectedCost x (.single k) = ∑ j, x.weights j * Z.cost j k := by
      simp only [ZeroSumGame.expectedCost, iConvexComb_single, iConvexComb_eq_univ_sum x]
    rwa [he] at h'
  have hy (j : A) : v ≤ ∑ k, y.weights k * Z.cost j k := by
    have h' : v ≤ Z.expectedCost (.single j) y := h (.single j) y
    have he : Z.expectedCost (.single j) y = ∑ k, y.weights k * Z.cost j k := by
      simp only [ZeroSumGame.expectedCost, iConvexComb_single, iConvexComb_eq_univ_sum y]
    rwa [he] at h'
  -- Averaging the best-reply inequalities against `x` and `y` compares each part with `v`.
  have hC (j : A) : ∑ k, Z.cost j k * p.weights (j, k) ≤ v * ∑ k, p.weights (j, k) :=
    calc ∑ k, Z.cost j k * p.weights (j, k)
        = ∑ q, x.weights q * ∑ k, Z.cost j k * p.weights (j, k) := by
          rw [← Finset.sum_mul, x.total_of_fintype, one_mul]
      _ ≤ ∑ q, x.weights q * ∑ k, Z.cost q k * p.weights (j, k) :=
          Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hrow j q) (x.weights_nonneg q)
      _ = ∑ k, (∑ q, x.weights q * Z.cost q k) * p.weights (j, k) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ ≤ v * ∑ k, p.weights (j, k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (hx k) (p.weights_nonneg _)
  have hD (k : B) : v * ∑ j, p.weights (j, k) ≤ ∑ j, Z.cost j k * p.weights (j, k) :=
    calc v * ∑ j, p.weights (j, k)
        ≤ ∑ j, (∑ r, y.weights r * Z.cost j r) * p.weights (j, k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hy j) (p.weights_nonneg _)
      _ = ∑ r, y.weights r * ∑ j, Z.cost j r * p.weights (j, k) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ ≤ ∑ r, y.weights r * ∑ j, Z.cost j k * p.weights (j, k) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hcol k r) (y.weights_nonneg r)
      _ = ∑ j, Z.cost j k * p.weights (j, k) := by
          rw [← Finset.sum_mul, y.total_of_fintype, one_mul]
  -- Both families add up to the same expected cost, so every inequality is an equality.
  have ht : ∑ k, ∑ j, Z.cost j k * p.weights (j, k) = ∑ j, ∑ k, Z.cost j k * p.weights (j, k) :=
    Finset.sum_comm
  have ht' : ∑ k, v * ∑ j, p.weights (j, k) = ∑ j, v * ∑ k, p.weights (j, k) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hD k
  have hsum' := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hC j
  have hCe := (Finset.sum_eq_sum_iff_of_le fun j _ => hC j).mp (by linarith)
  have hDe := (Finset.sum_eq_sum_iff_of_le fun k _ => hD k).mp (by linarith)
  exact ⟨fun j q => (hCe j (Finset.mem_univ j)).symm.trans_le (hrow j q),
    fun k r => (hcol k r).trans_eq (hDe k (Finset.mem_univ k)).symm⟩

end Aum87
