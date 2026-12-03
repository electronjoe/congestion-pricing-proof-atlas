import Statements
import Routine

open scoped BigOperators

namespace CongestionPricing.Proofs

open CongestionPricing CongestionPricing.Statements CongestionPricing.Routine

/-- Equivalence between source-`i` best-response optimality under prices `p` and the local
    KKT condition Eq. (14) on the open access-capacity domain. -/
lemma sourceBestResponse_iff_localKKT {I J : Type} [Fintype I] [Fintype J]
    (hconv : ConvexityStatement)
    (sys : CongestionSystem I J) (p : J → ℝ) (i : I) (xi : J → ℝ)
    (hxi : SourceFeasible sys i xi) :
    IsSourceBestResponse sys p i xi ↔
      ∃ αi : ℝ, ∀ j : J,
        (0 < xi j → marginalAccessCost sys i j (xi j) + p j = αi) ∧
        (xi j = 0 → αi ≤ marginalAccessCost sys i j (xi j) + p j) := by
  classical
  rcases hconv sys with ⟨_, hacc_conv, _, _, _⟩
  constructor
  · intro hbr
    rcases hbr with ⟨_, hmin⟩
    have hpair : ∀ j1 j2, 0 < xi j1 →
        marginalAccessCost sys i j1 (xi j1) + p j1 ≤
        marginalAccessCost sys i j2 (xi j2) + p j2 := by
      intro j1 j2 hj1_pos
      by_cases heq : j1 = j2
      · subst heq; exact le_rfl
      · let δ : ℝ := min (xi j1) (sys.accessCap i j2 - xi j2)
        have hδ : 0 < δ := lt_min hj1_pos (by linarith [hxi.2.2 j2])
        let pert : ℝ → J → ℝ := fun ε j' =>
          if j' = j1 then xi j1 - ε
          else if j' = j2 then xi j2 + ε
          else xi j'
        have hpert_feas : ∀ ε, 0 < ε → ε < δ → SourceFeasible sys i (pert ε) := by
          intro ε hε0 hεδ
          have hε1 : ε < xi j1 := lt_of_lt_of_le hεδ (min_le_left _ _)
          have hε2 : ε < sys.accessCap i j2 - xi j2 := lt_of_lt_of_le hεδ (min_le_right _ _)
          refine ⟨?_, ?_, ?_⟩
          · have hdiff : (∑ j' : J, pert ε j') - (∑ j' : J, xi j') = 0 := by
              rw [← Finset.sum_sub_distrib]
              have hterm : ∀ j' : J, pert ε j' - xi j' =
                  (if j' = j1 then -ε else 0) + (if j' = j2 then ε else 0) := by
                intro j'
                by_cases h1 : j' = j1
                · subst h1; simp [pert, heq]
                · by_cases h2 : j' = j2
                  · subst h2; simp [pert, h1]
                  · simp [pert, h1, h2]
              simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
              simp only [Finset.mem_univ, ↓reduceIte]
              ring
            linarith [hxi.1]
          · intro j'
            simp only [pert]
            split_ifs with h1 h2
            · linarith
            · linarith [hxi.2.1 j2]
            · exact hxi.2.1 j'
          · intro j'
            simp only [pert]
            split_ifs with h1 h2
            · subst h1; linarith [hxi.2.2 j']
            · subst h2; linarith
            · exact hxi.2.2 j'
        let h : ℝ → ℝ := fun ε =>
          (accessCost sys i j1 (xi j1 - ε) + p j1 * (xi j1 - ε)) +
          (accessCost sys i j2 (xi j2 + ε) + p j2 * (xi j2 + ε))
        have h_diff_eq : ∀ ε, sourceObj sys p i (pert ε) - sourceObj sys p i xi = h ε - h 0 := by
          intro ε
          unfold sourceObj
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ j' : J,
              (pert ε j' * sys.accessDelay i j' (pert ε j') + p j' * pert ε j') -
              (xi j' * sys.accessDelay i j' (xi j') + p j' * xi j') =
              (if j' = j1 then
                (accessCost sys i j1 (xi j1 - ε) + p j1 * (xi j1 - ε)) -
                (accessCost sys i j1 (xi j1) + p j1 * xi j1)
              else 0) +
              (if j' = j2 then
                (accessCost sys i j2 (xi j2 + ε) + p j2 * (xi j2 + ε)) -
                (accessCost sys i j2 (xi j2) + p j2 * xi j2)
              else 0) := by
            intro j'
            by_cases h1 : j' = j1
            · subst h1; simp [pert, heq, accessCost]
            · by_cases h2 : j' = j2
              · subst h2; simp [pert, h1, accessCost]
              · simp [pert, h1, h2]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte, h, sub_zero, add_zero]
          ring
        have hderiv_h : HasDerivAt h
            ((marginalAccessCost sys i j2 (xi j2) + p j2) -
             (marginalAccessCost sys i j1 (xi j1) + p j1)) 0 := by
          have hd_a1 : HasDerivAt (fun ε => accessCost sys i j1 (xi j1 - ε))
              (marginalAccessCost sys i j1 (xi j1) * (-1)) 0 := by
            have hg : HasDerivAt (accessCost sys i j1) (marginalAccessCost sys i j1 (xi j1)) (xi j1 - 0) := by
              rw [sub_zero]
              exact hasDerivAt_mul_self (sys.accessDelay_valid i j1).differentiableOn (hxi.2.2 j1)
            have hin : HasDerivAt (fun ε : ℝ => xi j1 - ε) (-1) 0 := by
              simpa using (hasDerivAt_const (0 : ℝ) (xi j1)).fun_sub (hasDerivAt_id (0 : ℝ))
            exact hg.comp 0 hin
          have hd_p1 : HasDerivAt (fun ε : ℝ => p j1 * (xi j1 - ε)) (p j1 * (-1)) 0 := by
            have hin : HasDerivAt (fun ε : ℝ => xi j1 - ε) (-1) 0 := by
              simpa using (hasDerivAt_const (0 : ℝ) (xi j1)).fun_sub (hasDerivAt_id (0 : ℝ))
            exact hin.const_mul (p j1)
          have hd_a2 : HasDerivAt (fun ε => accessCost sys i j2 (xi j2 + ε))
              (marginalAccessCost sys i j2 (xi j2) * 1) 0 := by
            have hg : HasDerivAt (accessCost sys i j2) (marginalAccessCost sys i j2 (xi j2)) (xi j2 + 0) := by
              rw [add_zero]
              exact hasDerivAt_mul_self (sys.accessDelay_valid i j2).differentiableOn (hxi.2.2 j2)
            have hin : HasDerivAt (fun ε : ℝ => xi j2 + ε) 1 0 := by
              simpa using (hasDerivAt_const (0 : ℝ) (xi j2)).fun_add (hasDerivAt_id (0 : ℝ))
            exact hg.comp 0 hin
          have hd_p2 : HasDerivAt (fun ε : ℝ => p j2 * (xi j2 + ε)) (p j2 * 1) 0 := by
            have hin : HasDerivAt (fun ε : ℝ => xi j2 + ε) 1 0 := by
              simpa using (hasDerivAt_const (0 : ℝ) (xi j2)).fun_add (hasDerivAt_id (0 : ℝ))
            exact hin.const_mul (p j2)
          have hall := (hd_a1.fun_add hd_p1).fun_add (hd_a2.fun_add hd_p2)
          have hring :
              marginalAccessCost sys i j1 (xi j1) * -1 + p j1 * -1 +
              (marginalAccessCost sys i j2 (xi j2) * 1 + p j2 * 1) =
              (marginalAccessCost sys i j2 (xi j2) + p j2) -
              (marginalAccessCost sys i j1 (xi j1) + p j1) := by ring
          rw [hring] at hall
          exact hall
        have hmin_h : ∀ ε, 0 < ε → ε < δ → h 0 ≤ h ε := by
          intro ε hε0 hεδ
          have hle := hmin (pert ε) (hpert_feas ε hε0 hεδ)
          linarith [h_diff_eq ε]
        have hge0 := nonneg_deriv_of_local_min_right hδ hderiv_h hmin_h
        linarith
    have hex_active : ∃ j0 : J, 0 < xi j0 := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ j : J, xi j = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (hxi.2.1 j)
      linarith [hxi.1, sys.srcRate_pos i]
    rcases hex_active with ⟨j0, hj0⟩
    refine ⟨marginalAccessCost sys i j0 (xi j0) + p j0, fun j => ⟨fun hpos => ?_, fun _ => ?_⟩⟩
    · exact le_antisymm (hpair j j0 hpos) (hpair j0 j hj0)
    · exact hpair j0 j hj0
  · rintro ⟨αi, hα⟩
    refine ⟨hxi, fun yi hyi => ?_⟩
    unfold sourceObj
    have hterm : ∀ j : J,
        (marginalAccessCost sys i j (xi j) + p j) * (yi j - xi j) ≤
          (yi j * sys.accessDelay i j (yi j) + p j * yi j) -
          (xi j * sys.accessDelay i j (xi j) + p j * xi j) := by
      intro j
      have hd : HasDerivAt (accessCost sys i j) (marginalAccessCost sys i j (xi j)) (xi j) :=
        hasDerivAt_mul_self (sys.accessDelay_valid i j).differentiableOn (hxi.2.2 j)
      have hcv := convexOn_first_order (hacc_conv i j)
        ⟨hxi.2.1 j, hxi.2.2 j⟩ ⟨hyi.2.1 j, hyi.2.2 j⟩ hd
      unfold accessCost at hcv
      linarith
    have hsum_le :
        (∑ j : J, (marginalAccessCost sys i j (xi j) + p j) * (yi j - xi j)) ≤
        (∑ j : J, (yi j * sys.accessDelay i j (yi j) + p j * yi j)) -
        (∑ j : J, (xi j * sys.accessDelay i j (xi j) + p j * xi j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => hterm j
    have hnonneg : 0 ≤ ∑ j : J, (marginalAccessCost sys i j (xi j) + p j) * (yi j - xi j) := by
      have hzero : αi * ∑ j : J, (yi j - xi j) = 0 := by
        rw [Finset.sum_sub_distrib, hyi.1, hxi.1, sub_self, mul_zero]
      have hshift :
          (∑ j : J, (marginalAccessCost sys i j (xi j) + p j) * (yi j - xi j)) =
          (∑ j : J, (marginalAccessCost sys i j (xi j) + p j - αi) * (yi j - xi j)) := by
        have hexp :
            (∑ j : J, (marginalAccessCost sys i j (xi j) + p j - αi) * (yi j - xi j)) =
            (∑ j : J, (marginalAccessCost sys i j (xi j) + p j) * (yi j - xi j)) -
            αi * ∑ j : J, (yi j - xi j) := by
          calc (∑ j : J, (marginalAccessCost sys i j (xi j) + p j - αi) * (yi j - xi j))
              = ∑ j : J, ((marginalAccessCost sys i j (xi j) + p j) * (yi j - xi j) -
                  αi * (yi j - xi j)) := Finset.sum_congr rfl fun j _ => sub_mul _ _ _
            _ = (∑ j : J, (marginalAccessCost sys i j (xi j) + p j) * (yi j - xi j)) -
                  ∑ j : J, αi * (yi j - xi j) := Finset.sum_sub_distrib _ _
            _ = (∑ j : J, (marginalAccessCost sys i j (xi j) + p j) * (yi j - xi j)) -
                  αi * ∑ j : J, (yi j - xi j) := by rw [← Finset.mul_sum]
        linarith
      rw [hshift]
      refine Finset.sum_nonneg fun j _ => ?_
      rcases eq_or_lt_of_le (hxi.2.1 j) with hzero | hpos
      · have hge := (hα j).2 hzero.symm
        have hy0 : 0 ≤ yi j - xi j := by linarith [hyi.2.1 j]
        exact mul_nonneg (by linarith) hy0
      · have heq := (hα j).1 hpos
        rw [heq, sub_self, zero_mul]
    linarith

/-- Proposition 1 (`prop:fixed_point_opt`, Section IV-H):
    Equivalence of best-response and local-KKT fixed points, and global system optimality
    of every feasible, price-consistent fixed point—without assuming convergence. -/
theorem fixed_point_opt_proved
    (hconv : ConvexityStatement)
    (hkkt : KKTConditionsStatement) :
    FixedPointOptStatement := by
  intro I J _ _ sys x p
  have hiff : FixedPointBestResponse sys x p ↔ FixedPointKKT sys x p := by
    unfold FixedPointBestResponse FixedPointKKT LocalKKT
    constructor
    · rintro ⟨hx, hp, hbr⟩
      refine ⟨hx, hp, fun i => (sourceBestResponse_iff_localKKT hconv sys p i (x i) (hx.1 i)).1 (hbr i)⟩
    · rintro ⟨hx, hp, hl⟩
      refine ⟨hx, hp, fun i => (sourceBestResponse_iff_localKKT hconv sys p i (x i) (hx.1 i)).2 (hl i)⟩
  have hkkt_opt : FixedPointKKT sys x p → IsGloballyOptimal sys x := by
    rintro ⟨hx, hp, hl⟩
    have hw : WardropCondition sys x := by
      choose α hα using hl
      refine ⟨α, fun i j => ?_⟩
      have hpj := hp j
      rw [← hpj]
      exact hα i j
    rcases hkkt sys x hx with ⟨hopt_iff_kkt, hkkt_iff_w⟩
    exact hopt_iff_kkt.2 (hkkt_iff_w.2 hw)
  exact ⟨hiff, hkkt_opt, fun hbr => hkkt_opt (hiff.1 hbr)⟩

end CongestionPricing.Proofs
