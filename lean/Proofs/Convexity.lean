import Statements
import Routine

open scoped BigOperators

namespace CongestionPricing.Proofs

open CongestionPricing CongestionPricing.Statements CongestionPricing.Routine

/-- Algebraic decomposition of the total flow-weighted end-to-end delay objective (Eq. 9). -/
lemma totalDelay_eq_decomp {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (x : I → J → ℝ) :
    totalDelay sys x =
      (∑ i : I, ∑ j : J, accessCost sys i j (x i j)) +
      ∑ j : J, serverCost sys j (aggLoad x j) := by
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

/-- The feasible set `{x | Feasible sys x}` is convex. -/
lemma feasible_convex {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) :
    Convex ℝ {x : I → J → ℝ | Feasible sys x} := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx_src, hx_srv⟩
  rcases hy with ⟨hy_src, hy_srv⟩
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rcases hx_src i with ⟨hxs, hx0, hxc⟩
    rcases hy_src i with ⟨hys, hy0, hyc⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hxs, hys]
      calc a * sys.srcRate i + b * sys.srcRate i = (a + b) * sys.srcRate i := by ring
        _ = sys.srcRate i := by rw [hab, one_mul]
    · intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx0 j)) (mul_nonneg hb (hy0 j))
    · intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simpa using hyc j
      · have h1 : a * x i j < a * sys.accessCap i j := mul_lt_mul_of_pos_left (hxc j) ha_pos
        have h2 : b * y i j ≤ b * sys.accessCap i j :=
          mul_le_mul_of_nonneg_left (le_of_lt (hyc j)) hb
        calc a * x i j + b * y i j < a * sys.accessCap i j + b * sys.accessCap i j := by linarith
          _ = (a + b) * sys.accessCap i j := by ring
          _ = sys.accessCap i j := by rw [hab, one_mul]
  · unfold aggLoad
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hx' : ∑ i : I, x i j < sys.serverCap j := hx_srv j
    have hy' : ∑ i : I, y i j < sys.serverCap j := hy_srv j
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simpa using hy'
    · have h1 : a * ∑ i : I, x i j < a * sys.serverCap j := mul_lt_mul_of_pos_left hx' ha_pos
      have h2 : b * ∑ i : I, y i j ≤ b * sys.serverCap j :=
        mul_le_mul_of_nonneg_left (le_of_lt hy') hb
      calc a * ∑ i : I, x i j + b * ∑ i : I, y i j
          < a * sys.serverCap j + b * sys.serverCap j := by linarith
        _ = (a + b) * sys.serverCap j := by ring
        _ = sys.serverCap j := by rw [hab, one_mul]

/-- Section IV-A (`claim:convexity`) proved unconditionally. -/
theorem convexity_proved : ConvexityStatement := by
  intro I J _ _ sys
  have hacc : ∀ i j, ConvexOn ℝ (Set.Ico 0 (sys.accessCap i j)) (accessCost sys i j) := by
    intro i j
    exact convexOn_mul_self_of_strictMono_convex
      (sys.accessDelay_valid i j).strictMonoOn (sys.accessDelay_valid i j).convexOn
  have hsrv : ∀ j, ConvexOn ℝ (Set.Ico 0 (sys.serverCap j)) (serverCost sys j) := by
    intro j
    exact convexOn_mul_self_of_strictMono_convex
      (sys.serverDelay_valid j).strictMonoOn (sys.serverDelay_valid j).convexOn
  have hfeas : Convex ℝ {x : I → J → ℝ | Feasible sys x} := feasible_convex sys
  refine ⟨totalDelay_eq_decomp sys, hacc, hsrv, hfeas, ⟨hfeas, ?_⟩⟩
  intro x hx y hy a b ha hb hab
  rw [totalDelay_eq_decomp sys (a • x + b • y),
      totalDelay_eq_decomp sys x, totalDelay_eq_decomp sys y]
  simp only [smul_eq_mul]
  have hsum_acc :
      (∑ i : I, ∑ j : J, accessCost sys i j ((a • x + b • y) i j)) ≤
      a * (∑ i : I, ∑ j : J, accessCost sys i j (x i j)) +
      b * (∑ i : I, ∑ j : J, accessCost sys i j (y i j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hxi : x i j ∈ Set.Ico 0 (sys.accessCap i j) := ⟨(hx.1 i).2.1 j, (hx.1 i).2.2 j⟩
    have hyi : y i j ∈ Set.Ico 0 (sys.accessCap i j) := ⟨(hy.1 i).2.1 j, (hy.1 i).2.2 j⟩
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (hacc i j).2 hxi hyi ha hb hab
  have hsum_srv :
      (∑ j : J, serverCost sys j (aggLoad (a • x + b • y) j)) ≤
      a * (∑ j : J, serverCost sys j (aggLoad x j)) +
      b * (∑ j : J, serverCost sys j (aggLoad y j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hagg : aggLoad (a • x + b • y) j = a * aggLoad x j + b * aggLoad y j := by
      unfold aggLoad
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hxj : aggLoad x j ∈ Set.Ico 0 (sys.serverCap j) :=
      ⟨Finset.sum_nonneg fun i _ => (hx.1 i).2.1 j, hx.2 j⟩
    have hyj : aggLoad y j ∈ Set.Ico 0 (sys.serverCap j) :=
      ⟨Finset.sum_nonneg fun i _ => (hy.1 i).2.1 j, hy.2 j⟩
    rw [hagg]
    simpa [smul_eq_mul] using (hsrv j).2 hxj hyj ha hb hab
  linarith

end CongestionPricing.Proofs
