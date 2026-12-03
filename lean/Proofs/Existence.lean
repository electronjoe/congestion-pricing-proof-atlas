import Statements
import Routine

open Filter Topology
open scoped BigOperators

namespace CongestionPricing.Proofs

open CongestionPricing CongestionPricing.Statements CongestionPricing.Routine

/-- Auxiliary upper-bound extraction: if `g(r) → +∞` as `r ↑ μ` (`0 < μ`), then for any
    threshold `U`, there is `u < μ` such that every `r ∈ [0, μ)` with `g(r) ≤ U` satisfies `r ≤ u`. -/
lemma exists_lt_of_tendsto_atTop_Iio
    {μ U : ℝ} {g : ℝ → ℝ} (hμ : 0 < μ)
    (hdiv : Tendsto g (nhdsWithin μ (Set.Iio μ)) atTop) :
    ∃ u : ℝ, 0 ≤ u ∧ u < μ ∧ ∀ r, 0 ≤ r → r < μ → g r ≤ U → r ≤ u := by
  have hmem : {r : ℝ | U + 1 ≤ g r} ∈ nhdsWithin μ (Set.Iio μ) :=
    hdiv.eventually (Filter.eventually_ge_atTop (U + 1))
  rw [Metric.mem_nhdsWithin_iff] at hmem
  rcases hmem with ⟨δ, hδ, hsub⟩
  refine ⟨max 0 (μ - δ / 2), le_max_left _ _, max_lt hμ (by linarith), fun r _ hr_lt hgr => ?_⟩
  by_contra hgt
  push Not at hgt
  have hr_gt : μ - δ / 2 < r := lt_of_le_of_lt (le_max_right _ _) hgt
  have hdist : dist r μ < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hge : U + 1 ≤ g r := hsub ⟨hdist, hr_lt⟩
  linarith

/-- Section IV-A (`claim:existence`):
    When the open stability domain is nonempty and the delay functions diverge at capacity,
    the flow-weighted end-to-end delay minimization problem admits a global optimal solution. -/
theorem existence_proved : ExistenceStatement := by
  intro I J _ _ sys ⟨x₀, hx₀⟩
  -- Decompose objective (local algebraic identity).
  have hdecomp : ∀ x : I → J → ℝ,
      totalDelay sys x =
        (∑ i : I, ∑ j : J, accessCost sys i j (x i j)) +
        ∑ j : J, serverCost sys j (aggLoad x j) := by
    intro x
    unfold totalDelay e2eDelay accessCost serverCost aggLoad
    have h1 :
        (∑ i : I, ∑ j : J, x i j * (sys.accessDelay i j (x i j) +
            sys.serverDelay j (∑ i' : I, x i' j))) =
        (∑ i : I, ∑ j : J, x i j * sys.accessDelay i j (x i j)) +
        (∑ i : I, ∑ j : J, x i j * sys.serverDelay j (∑ i' : I, x i' j)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h1]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
  -- Uniform lower bounds on each access and server cost term over `[0, μ)`.
  have hBa : ∀ i j, ∃ B : ℝ, ∀ r ∈ Set.Ico 0 (sys.accessCap i j), B ≤ accessCost sys i j r :=
    fun i j => mul_bddBelow_on_Ico (sys.accessDelay_valid i j).cap_pos
      (sys.accessDelay_valid i j).strictMonoOn
  have hBs : ∀ j, ∃ B : ℝ, ∀ r ∈ Set.Ico 0 (sys.serverCap j), B ≤ serverCost sys j r :=
    fun j => mul_bddBelow_on_Ico (sys.serverDelay_valid j).cap_pos
      (sys.serverDelay_valid j).strictMonoOn
  choose Ba hBa_le using hBa
  choose Bs hBs_le using hBs
  let M : ℝ := totalDelay sys x₀
  let Btot : ℝ := (∑ i : I, ∑ j : J, Ba i j) + ∑ j : J, Bs j
  -- Extract strict interior upper bounds for the sublevel set `F(x) ≤ M`.
  have hu_acc_ex : ∀ i j, ∃ u : ℝ, 0 ≤ u ∧ u < sys.accessCap i j ∧
      ∀ r, 0 ≤ r → r < sys.accessCap i j → accessCost sys i j r ≤ M - Btot + Ba i j → r ≤ u := by
    intro i j
    exact exists_lt_of_tendsto_atTop_Iio (sys.accessDelay_valid i j).cap_pos
      (mul_tendsto_atTop_of_tendsto_atTop (sys.accessDelay_valid i j).cap_pos
        (sys.accessDelay_valid i j).tendsto_atTop)
  have hu_srv_ex : ∀ j, ∃ u : ℝ, 0 ≤ u ∧ u < sys.serverCap j ∧
      ∀ r, 0 ≤ r → r < sys.serverCap j → serverCost sys j r ≤ M - Btot + Bs j → r ≤ u := by
    intro j
    exact exists_lt_of_tendsto_atTop_Iio (sys.serverDelay_valid j).cap_pos
      (mul_tendsto_atTop_of_tendsto_atTop (sys.serverDelay_valid j).cap_pos
        (sys.serverDelay_valid j).tendsto_atTop)
  choose u_acc hu_acc0 hu_acc_lt hu_acc_imp using hu_acc_ex
  choose u_srv hu_srv0 hu_srv_lt hu_srv_imp using hu_srv_ex
  -- Closed, bounded sublevel-containing box `S`.
  let S : Set (I → J → ℝ) :=
    {x | (∀ i : I, ∑ j : J, x i j = sys.srcRate i) ∧
         (∀ i j, 0 ≤ x i j ∧ x i j ≤ u_acc i j) ∧
         (∀ j : J, aggLoad x j ≤ u_srv j)}
  -- Any feasible `x` with `totalDelay sys x ≤ M` lies in `S`.
  have hsublevel : ∀ x, Feasible sys x → totalDelay sys x ≤ M → x ∈ S := by
    intro x hx hle
    have hacc_all : ∀ i j, Ba i j ≤ accessCost sys i j (x i j) :=
      fun i j => hBa_le i j (x i j) ⟨(hx.1 i).2.1 j, (hx.1 i).2.2 j⟩
    have hsrv_all : ∀ j, Bs j ≤ serverCost sys j (aggLoad x j) :=
      fun j => hBs_le j (aggLoad x j) ⟨Finset.sum_nonneg fun i _ => (hx.1 i).2.1 j, hx.2 j⟩
    have hsum_acc_ge : (∑ i : I, ∑ j : J, Ba i j) ≤ ∑ i : I, ∑ j : J, accessCost sys i j (x i j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hacc_all i j
    have hsum_srv_ge : (∑ j : J, Bs j) ≤ ∑ j : J, serverCost sys j (aggLoad x j) :=
      Finset.sum_le_sum fun j _ => hsrv_all j
    refine ⟨fun i => (hx.1 i).1, fun i j => ⟨(hx.1 i).2.1 j, ?_⟩, fun j => ?_⟩
    · apply hu_acc_imp i j (x i j) ((hx.1 i).2.1 j) ((hx.1 i).2.2 j)
      have hterm_ge : accessCost sys i j (x i j) - Ba i j ≤
          (∑ i' : I, ∑ j' : J, accessCost sys i' j' (x i' j')) - (∑ i' : I, ∑ j' : J, Ba i' j') := by
        rw [← Finset.sum_sub_distrib]
        have hinner : accessCost sys i j (x i j) - Ba i j ≤
            (∑ j' : J, accessCost sys i j' (x i j')) - (∑ j' : J, Ba i j') := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.single_le_sum (fun j' _ => sub_nonneg.2 (hacc_all i j')) (Finset.mem_univ j)
        exact le_trans hinner (Finset.single_le_sum
          (fun i' _ => sub_nonneg.2 (Finset.sum_le_sum fun j' _ => hacc_all i' j'))
          (Finset.mem_univ i))
      rw [hdecomp x] at hle
      linarith
    · apply hu_srv_imp j (aggLoad x j) (Finset.sum_nonneg fun i _ => (hx.1 i).2.1 j) (hx.2 j)
      have hterm_ge : serverCost sys j (aggLoad x j) - Bs j ≤
          (∑ j' : J, serverCost sys j' (aggLoad x j')) - (∑ j' : J, Bs j') := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.single_le_sum (fun j' _ => sub_nonneg.2 (hsrv_all j')) (Finset.mem_univ j)
      rw [hdecomp x] at hle
      linarith
  -- Every point in `S` is feasible.
  have hS_feas : ∀ x ∈ S, Feasible sys x := by
    intro x hx
    exact ⟨fun i => ⟨hx.1 i, fun j => (hx.2.1 i j).1,
        fun j => lt_of_le_of_lt (hx.2.1 i j).2 (hu_acc_lt i j)⟩,
      fun j => lt_of_le_of_lt (hx.2.2 j) (hu_srv_lt j)⟩
  -- `S` is compact as a closed subset of the compact box `∏ i, ∏ j, [0, u_acc i j]`.
  let box : Set (I → J → ℝ) :=
    Set.univ.pi fun i => Set.univ.pi fun j => Set.Icc 0 (u_acc i j)
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_Icc
  have hS_sub : S ⊆ box := fun x hx i _ j _ => hx.2.1 i j
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {x : I → J → ℝ | ∀ i : I, ∑ j : J, x i j = sys.srcRate i} := by
      have heq : {x : I → J → ℝ | ∀ i : I, ∑ j : J, x i j = sys.srcRate i} =
          ⋂ i : I, {x : I → J → ℝ | ∑ j : J, x i j = sys.srcRate i} := by ext x; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_eq
        (continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply i))
        continuous_const
    have h2 : IsClosed {x : I → J → ℝ | ∀ i j, 0 ≤ x i j ∧ x i j ≤ u_acc i j} := by
      have heq : {x : I → J → ℝ | ∀ i j, 0 ≤ x i j ∧ x i j ≤ u_acc i j} =
          ⋂ i : I, ⋂ j : J, {x : I → J → ℝ | 0 ≤ x i j ∧ x i j ≤ u_acc i j} := by ext x; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun j => by
        have hcoord : Continuous (fun x : I → J → ℝ => x i j) :=
          (continuous_apply j).comp (continuous_apply i)
        exact (isClosed_le continuous_const hcoord).inter (isClosed_le hcoord continuous_const)
    have h3 : IsClosed {x : I → J → ℝ | ∀ j : J, aggLoad x j ≤ u_srv j} := by
      have heq : {x : I → J → ℝ | ∀ j : J, aggLoad x j ≤ u_srv j} =
          ⋂ j : J, {x : I → J → ℝ | aggLoad x j ≤ u_srv j} := by ext x; simp
      rw [heq]
      exact isClosed_iInter fun j => isClosed_le
        (continuous_finsetSum _ fun i _ => (continuous_apply j).comp (continuous_apply i))
        continuous_const
    exact h1.inter (h2.inter h3)
  have hS_compact : IsCompact S := hbox_compact.of_isClosed_subset hS_closed hS_sub
  -- `totalDelay sys` is continuous on `S`.
  have hcont : ContinuousOn (totalDelay sys) S := by
    have hfun : totalDelay sys = fun x =>
        (∑ i : I, ∑ j : J, accessCost sys i j (x i j)) +
        ∑ j : J, serverCost sys j (aggLoad x j) := funext hdecomp
    rw [hfun]
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      have hcoord : ContinuousOn (fun x : I → J → ℝ => x i j) S :=
        ((continuous_apply j).comp (continuous_apply i)).continuousOn
      have hmaps : Set.MapsTo (fun x : I → J → ℝ => x i j) S (Set.Iio (sys.accessCap i j)) :=
        fun x hx => lt_of_le_of_lt (hx.2.1 i j).2 (hu_acc_lt i j)
      exact hcoord.mul ((sys.accessDelay_valid i j).continuousOn.comp hcoord hmaps)
    · refine continuousOn_finsetSum _ fun j _ => ?_
      have hagg : ContinuousOn (fun x : I → J → ℝ => aggLoad x j) S :=
        (continuous_finsetSum _ fun i _ => (continuous_apply j).comp (continuous_apply i)).continuousOn
      have hmaps : Set.MapsTo (fun x : I → J → ℝ => aggLoad x j) S (Set.Iio (sys.serverCap j)) :=
        fun x hx => lt_of_le_of_lt (hx.2.2 j) (hu_srv_lt j)
      exact hagg.mul ((sys.serverDelay_valid j).continuousOn.comp hagg hmaps)
  -- Apply Extreme Value Theorem on `S`.
  have hx₀S : x₀ ∈ S := hsublevel x₀ hx₀ le_rfl
  rcases hS_compact.exists_isMinOn ⟨x₀, hx₀S⟩ hcont with ⟨x_star, hx_starS, hx_star_min⟩
  refine ⟨x_star, hS_feas x_star hx_starS, fun y hy => ?_⟩
  by_cases hle : totalDelay sys y ≤ M
  · exact hx_star_min (hsublevel y hy hle)
  · push Not at hle
    exact le_trans (hx_star_min hx₀S) (le_of_lt hle)

end CongestionPricing.Proofs
