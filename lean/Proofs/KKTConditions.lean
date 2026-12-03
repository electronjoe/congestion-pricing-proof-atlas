import Statements
import Routine

open scoped BigOperators

namespace CongestionPricing.Proofs

open CongestionPricing CongestionPricing.Statements CongestionPricing.Routine

/-- Centralized KKT conditions are equivalent to Wardrop total marginal delay equalization
    for any feasible allocation. -/
lemma centralizedKKT_iff_wardrop {I J : Type} [Fintype I] [Fintype J]
    (sys : CongestionSystem I J) (x : I → J → ℝ) (hx : Feasible sys x) :
    CentralizedKKT sys x ↔ WardropCondition sys x := by
  constructor
  · rintro ⟨α, β, hβ0, hcomp, hstat⟩
    refine ⟨α, fun i j => ⟨fun hpos => ?_, fun hzero => ?_⟩⟩
    · have hβij : β i j = 0 := by
        have h := hcomp i j
        rcases mul_eq_zero.1 h with h1 | h2
        · exact h1
        · linarith
      linarith [hstat i j]
    · linarith [hstat i j, hβ0 i j]
  · rintro ⟨α, hw⟩
    refine ⟨α, fun i j => marginalAccessCost sys i j (x i j) +
      marginalServerCost sys j (aggLoad x j) - α i, ?_, ?_, ?_⟩
    · intro i j
      rcases eq_or_lt_of_le ((hx.1 i).2.1 j) with hzero | hpos
      · linarith [(hw i j).2 hzero.symm]
      · linarith [(hw i j).1 hpos]
    · intro i j
      rcases eq_or_lt_of_le ((hx.1 i).2.1 j) with hzero | hpos
      · rw [← hzero, mul_zero]
      · have heq := (hw i j).1 hpos
        dsimp only
        rw [heq, sub_self, zero_mul]
    · intro i j; ring

/-- Sufficiency of Wardrop conditions for global optimality, given convexity from Section IV-A. -/
lemma wardrop_implies_optimal {I J : Type} [Fintype I] [Fintype J]
    (hconv_stmt : ConvexityStatement)
    (sys : CongestionSystem I J) (x : I → J → ℝ) (hx : Feasible sys x)
    (hw : WardropCondition sys x) :
    IsGloballyOptimal sys x := by
  rcases hconv_stmt sys with ⟨hdecomp, hacc_conv, hsrv_conv, _, _⟩
  rcases hw with ⟨α, hα⟩
  refine ⟨hx, fun y hy => ?_⟩
  rw [hdecomp x, hdecomp y]
  have hacc_ineq :
      ∀ i j, marginalAccessCost sys i j (x i j) * (y i j - x i j) ≤
        accessCost sys i j (y i j) - accessCost sys i j (x i j) := by
    intro i j
    have hd : HasDerivAt (accessCost sys i j) (marginalAccessCost sys i j (x i j)) (x i j) :=
      hasDerivAt_mul_self (sys.accessDelay_valid i j).differentiableOn ((hx.1 i).2.2 j)
    exact convexOn_first_order (hacc_conv i j)
      ⟨(hx.1 i).2.1 j, (hx.1 i).2.2 j⟩ ⟨(hy.1 i).2.1 j, (hy.1 i).2.2 j⟩ hd
  have hsrv_ineq :
      ∀ j, marginalServerCost sys j (aggLoad x j) * (aggLoad y j - aggLoad x j) ≤
        serverCost sys j (aggLoad y j) - serverCost sys j (aggLoad x j) := by
    intro j
    have hd : HasDerivAt (serverCost sys j) (marginalServerCost sys j (aggLoad x j)) (aggLoad x j) :=
      hasDerivAt_mul_self (sys.serverDelay_valid j).differentiableOn (hx.2 j)
    exact convexOn_first_order (hsrv_conv j)
      ⟨Finset.sum_nonneg fun i _ => (hx.1 i).2.1 j, hx.2 j⟩
      ⟨Finset.sum_nonneg fun i _ => (hy.1 i).2.1 j, hy.2 j⟩ hd
  have hsum_acc :
      (∑ i : I, ∑ j : J, marginalAccessCost sys i j (x i j) * (y i j - x i j)) ≤
      (∑ i : I, ∑ j : J, accessCost sys i j (y i j)) -
      (∑ i : I, ∑ j : J, accessCost sys i j (x i j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => hacc_ineq i j
  have hsum_srv :
      (∑ j : J, marginalServerCost sys j (aggLoad x j) * (aggLoad y j - aggLoad x j)) ≤
      (∑ j : J, serverCost sys j (aggLoad y j)) -
      (∑ j : J, serverCost sys j (aggLoad x j)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => hsrv_ineq j
  have hsrv_rewrite :
      (∑ j : J, marginalServerCost sys j (aggLoad x j) * (aggLoad y j - aggLoad x j)) =
      (∑ i : I, ∑ j : J, marginalServerCost sys j (aggLoad x j) * (y i j - x i j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold aggLoad
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  have hnonneg :
      0 ≤ ∑ i : I, ∑ j : J,
        (marginalAccessCost sys i j (x i j) + marginalServerCost sys j (aggLoad x j)) *
          (y i j - x i j) := by
    have hshift :
        (∑ i : I, ∑ j : J,
          (marginalAccessCost sys i j (x i j) + marginalServerCost sys j (aggLoad x j)) *
            (y i j - x i j)) =
        (∑ i : I, ∑ j : J,
          (marginalAccessCost sys i j (x i j) + marginalServerCost sys j (aggLoad x j) - α i) *
            (y i j - x i j)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hzero : α i * ∑ j : J, (y i j - x i j) = 0 := by
        rw [Finset.sum_sub_distrib, (hy.1 i).1, (hx.1 i).1, sub_self, mul_zero]
      have hexp :
          (∑ j : J, (marginalAccessCost sys i j (x i j) +
            marginalServerCost sys j (aggLoad x j) - α i) * (y i j - x i j)) =
          (∑ j : J, (marginalAccessCost sys i j (x i j) +
            marginalServerCost sys j (aggLoad x j)) * (y i j - x i j)) -
          α i * ∑ j : J, (y i j - x i j) := by
        calc (∑ j : J, (marginalAccessCost sys i j (x i j) +
                marginalServerCost sys j (aggLoad x j) - α i) * (y i j - x i j))
            = ∑ j : J, ((marginalAccessCost sys i j (x i j) +
                marginalServerCost sys j (aggLoad x j)) * (y i j - x i j) -
                α i * (y i j - x i j)) := Finset.sum_congr rfl fun j _ => sub_mul _ _ _
          _ = (∑ j : J, (marginalAccessCost sys i j (x i j) +
                marginalServerCost sys j (aggLoad x j)) * (y i j - x i j)) -
                ∑ j : J, α i * (y i j - x i j) := Finset.sum_sub_distrib _ _
          _ = (∑ j : J, (marginalAccessCost sys i j (x i j) +
                marginalServerCost sys j (aggLoad x j)) * (y i j - x i j)) -
                α i * ∑ j : J, (y i j - x i j) := by rw [← Finset.mul_sum]
      linarith
    rw [hshift]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rcases eq_or_lt_of_le ((hx.1 i).2.1 j) with hzero | hpos
    · have hge := (hα i j).2 hzero.symm
      have hy0 : 0 ≤ y i j - x i j := by linarith [(hy.1 i).2.1 j]
      exact mul_nonneg (by linarith) hy0
    · have heq := (hα i j).1 hpos
      rw [heq, sub_self, zero_mul]
  have hcombine :
      (∑ i : I, ∑ j : J, marginalAccessCost sys i j (x i j) * (y i j - x i j)) +
      (∑ i : I, ∑ j : J, marginalServerCost sys j (aggLoad x j) * (y i j - x i j)) =
      (∑ i : I, ∑ j : J,
        (marginalAccessCost sys i j (x i j) + marginalServerCost sys j (aggLoad x j)) *
          (y i j - x i j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Necessity of Wardrop conditions for a globally optimal allocation on the open stability
    domain, via elementary pairwise flow transfers. -/
lemma optimal_implies_wardrop {I J : Type} [Fintype I] [Fintype J]
    (hconv_stmt : ConvexityStatement)
    (sys : CongestionSystem I J) (x : I → J → ℝ)
    (hopt : IsGloballyOptimal sys x) :
    WardropCondition sys x := by
  classical
  rcases hconv_stmt sys with ⟨hdecomp, _, _, _, _⟩
  rcases hopt with ⟨hx, hmin⟩
  -- Key pairwise inequality: whenever `x i j1 > 0`, total marginal cost at `(i, j1)` ≤ at `(i, j2)`.
  have hpair : ∀ i j1 j2, 0 < x i j1 →
      marginalAccessCost sys i j1 (x i j1) + marginalServerCost sys j1 (aggLoad x j1) ≤
      marginalAccessCost sys i j2 (x i j2) + marginalServerCost sys j2 (aggLoad x j2) := by
    intro i j1 j2 hj1_pos
    by_cases heq : j1 = j2
    · subst heq; exact le_rfl
    · let δ : ℝ := min (x i j1) (min (sys.accessCap i j2 - x i j2) (sys.serverCap j2 - aggLoad x j2))
      have hδ : 0 < δ := by
        refine lt_min hj1_pos (lt_min ?_ ?_)
        · linarith [(hx.1 i).2.2 j2]
        · linarith [hx.2 j2]
      let pert : ℝ → I → J → ℝ := fun ε i' j' =>
        if i' = i then
          if j' = j1 then x i j1 - ε
          else if j' = j2 then x i j2 + ε
          else x i j'
        else x i' j'
      have hpert_feas : ∀ ε, 0 < ε → ε < δ → Feasible sys (pert ε) := by
        intro ε hε0 hεδ
        have hε1 : ε < x i j1 := lt_of_lt_of_le hεδ (min_le_left _ _)
        have hε2 : ε < sys.accessCap i j2 - x i j2 :=
          lt_of_lt_of_le hεδ (le_trans (min_le_right _ _) (min_le_left _ _))
        have hε3 : ε < sys.serverCap j2 - aggLoad x j2 :=
          lt_of_lt_of_le hεδ (le_trans (min_le_right _ _) (min_le_right _ _))
        refine ⟨fun i' => ?_, fun j' => ?_⟩
        · by_cases hi : i' = i
          · subst hi
            refine ⟨?_, ?_, ?_⟩
            · have hsum_diff :
                  (∑ j' : J, pert ε i' j') - (∑ j' : J, x i' j') = 0 := by
                rw [← Finset.sum_sub_distrib]
                have hterm : ∀ j' : J, pert ε i' j' - x i' j' =
                    (if j' = j1 then -ε else 0) + (if j' = j2 then ε else 0) := by
                  intro j'
                  simp only [pert, ↓reduceIte]
                  by_cases h1 : j' = j1
                  · subst h1; simp [heq]
                  · by_cases h2 : j' = j2
                    · subst h2; simp [h1]
                    · simp [h1, h2]
                simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
                simp only [Finset.mem_univ, ↓reduceIte]
                ring
              linarith [(hx.1 i').1]
            · intro j'
              simp only [pert, ↓reduceIte]
              split_ifs with h1 h2
              · linarith
              · linarith [(hx.1 i').2.1 j2]
              · exact (hx.1 i').2.1 j'
            · intro j'
              simp only [pert, ↓reduceIte]
              split_ifs with h1 h2
              · subst h1; linarith [(hx.1 i').2.2 j']
              · subst h2; linarith
              · exact (hx.1 i').2.2 j'
          · simpa [pert, hi] using hx.1 i'
        · have hagg_eq : aggLoad (pert ε) j' =
              aggLoad x j' + (if j' = j1 then -ε else if j' = j2 then ε else 0) := by
            unfold aggLoad
            have hdiff :
                (∑ i' : I, pert ε i' j') - (∑ i' : I, x i' j') =
                  (if j' = j1 then -ε else if j' = j2 then ε else 0) := by
              rw [← Finset.sum_sub_distrib]
              have hterm : ∀ i' : I, pert ε i' j' - x i' j' =
                  if i' = i then (if j' = j1 then -ε else if j' = j2 then ε else 0) else 0 := by
                intro i'
                by_cases hi : i' = i
                · subst hi; simp only [pert, ↓reduceIte]
                  split_ifs with h1 h2
                  · subst h1; ring
                  · subst h2; ring
                  · ring
                · simp [pert, hi]
              simp_rw [hterm, Finset.sum_ite_eq']
              simp only [Finset.mem_univ, ↓reduceIte]
            linarith
          rw [hagg_eq]
          split_ifs with h1 h2
          · subst h1; linarith [hx.2 j']
          · subst h2; linarith
          · linarith [hx.2 j']
      -- Reduce `totalDelay sys (pert ε) - totalDelay sys x` to a 4-term function of `ε`.
      let h : ℝ → ℝ := fun ε =>
        accessCost sys i j1 (x i j1 - ε) + accessCost sys i j2 (x i j2 + ε) +
        serverCost sys j1 (aggLoad x j1 - ε) + serverCost sys j2 (aggLoad x j2 + ε)
      have h_diff_eq : ∀ ε, totalDelay sys (pert ε) - totalDelay sys x = h ε - h 0 := by
        intro ε
        rw [hdecomp (pert ε), hdecomp x]
        have hacc_diff :
            (∑ i' : I, ∑ j' : J, accessCost sys i' j' (pert ε i' j')) -
            (∑ i' : I, ∑ j' : J, accessCost sys i' j' (x i' j')) =
            (accessCost sys i j1 (x i j1 - ε) - accessCost sys i j1 (x i j1)) +
            (accessCost sys i j2 (x i j2 + ε) - accessCost sys i j2 (x i j2)) := by
          rw [← Finset.sum_sub_distrib]
          have houter : ∀ i' : I,
              (∑ j' : J, accessCost sys i' j' (pert ε i' j')) -
              (∑ j' : J, accessCost sys i' j' (x i' j')) =
              if i' = i then
                (accessCost sys i j1 (x i j1 - ε) - accessCost sys i j1 (x i j1)) +
                (accessCost sys i j2 (x i j2 + ε) - accessCost sys i j2 (x i j2))
              else 0 := by
            intro i'
            by_cases hi : i' = i
            · subst hi
              rw [if_pos rfl, ← Finset.sum_sub_distrib]
              have hinner : ∀ j' : J,
                  accessCost sys i' j' (pert ε i' j') - accessCost sys i' j' (x i' j') =
                  (if j' = j1 then accessCost sys i' j1 (x i' j1 - ε) - accessCost sys i' j1 (x i' j1) else 0) +
                  (if j' = j2 then accessCost sys i' j2 (x i' j2 + ε) - accessCost sys i' j2 (x i' j2) else 0) := by
                intro j'
                simp only [pert, ↓reduceIte]
                by_cases h1 : j' = j1
                · subst h1; simp [heq]
                · by_cases h2 : j' = j2
                  · subst h2; simp [h1]
                  · simp [h1, h2]
              simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq']
              simp only [Finset.mem_univ, ↓reduceIte]
            · rw [if_neg hi, ← Finset.sum_sub_distrib]
              exact Finset.sum_eq_zero fun j' _ => by simp [pert, hi]
          simp_rw [houter, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        have hsrv_diff :
            (∑ j' : J, serverCost sys j' (aggLoad (pert ε) j')) -
            (∑ j' : J, serverCost sys j' (aggLoad x j')) =
            (serverCost sys j1 (aggLoad x j1 - ε) - serverCost sys j1 (aggLoad x j1)) +
            (serverCost sys j2 (aggLoad x j2 + ε) - serverCost sys j2 (aggLoad x j2)) := by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ j' : J,
              serverCost sys j' (aggLoad (pert ε) j') - serverCost sys j' (aggLoad x j') =
              (if j' = j1 then serverCost sys j1 (aggLoad x j1 - ε) - serverCost sys j1 (aggLoad x j1) else 0) +
              (if j' = j2 then serverCost sys j2 (aggLoad x j2 + ε) - serverCost sys j2 (aggLoad x j2) else 0) := by
            intro j'
            have hagg_eq : aggLoad (pert ε) j' =
                aggLoad x j' + (if j' = j1 then -ε else if j' = j2 then ε else 0) := by
              unfold aggLoad
              have hd : (∑ i' : I, pert ε i' j') - (∑ i' : I, x i' j') =
                  (if j' = j1 then -ε else if j' = j2 then ε else 0) := by
                rw [← Finset.sum_sub_distrib]
                have ht : ∀ i' : I, pert ε i' j' - x i' j' =
                    if i' = i then (if j' = j1 then -ε else if j' = j2 then ε else 0) else 0 := by
                  intro i'
                  by_cases hi : i' = i
                  · subst hi; simp only [pert, ↓reduceIte]
                    split_ifs with h1 h2
                    · subst h1; ring
                    · subst h2; ring
                    · ring
                  · simp [pert, hi]
                simp_rw [ht, Finset.sum_ite_eq']
                simp only [Finset.mem_univ, ↓reduceIte]
              linarith
            rw [hagg_eq]
            by_cases h1 : j' = j1
            · subst h1; simp [heq, sub_eq_add_neg]
            · by_cases h2 : j' = j2
              · subst h2; simp [h1]
              · simp [h1, h2]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        simp only [h, sub_zero, add_zero]
        linarith
      have hderiv_h : HasDerivAt h
          ((marginalAccessCost sys i j2 (x i j2) + marginalServerCost sys j2 (aggLoad x j2)) -
           (marginalAccessCost sys i j1 (x i j1) + marginalServerCost sys j1 (aggLoad x j1))) 0 := by
        have hd_a1 : HasDerivAt (fun ε => accessCost sys i j1 (x i j1 - ε))
            (marginalAccessCost sys i j1 (x i j1) * (-1)) 0 := by
          have hg : HasDerivAt (accessCost sys i j1) (marginalAccessCost sys i j1 (x i j1)) (x i j1 - 0) := by
            rw [sub_zero]
            exact hasDerivAt_mul_self (sys.accessDelay_valid i j1).differentiableOn ((hx.1 i).2.2 j1)
          have hin : HasDerivAt (fun ε : ℝ => x i j1 - ε) (-1) 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) (x i j1)).fun_sub (hasDerivAt_id (0 : ℝ))
          exact hg.comp 0 hin
        have hd_a2 : HasDerivAt (fun ε => accessCost sys i j2 (x i j2 + ε))
            (marginalAccessCost sys i j2 (x i j2) * 1) 0 := by
          have hg : HasDerivAt (accessCost sys i j2) (marginalAccessCost sys i j2 (x i j2)) (x i j2 + 0) := by
            rw [add_zero]
            exact hasDerivAt_mul_self (sys.accessDelay_valid i j2).differentiableOn ((hx.1 i).2.2 j2)
          have hin : HasDerivAt (fun ε : ℝ => x i j2 + ε) 1 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) (x i j2)).fun_add (hasDerivAt_id (0 : ℝ))
          exact hg.comp 0 hin
        have hd_s1 : HasDerivAt (fun ε => serverCost sys j1 (aggLoad x j1 - ε))
            (marginalServerCost sys j1 (aggLoad x j1) * (-1)) 0 := by
          have hg : HasDerivAt (serverCost sys j1) (marginalServerCost sys j1 (aggLoad x j1)) (aggLoad x j1 - 0) := by
            rw [sub_zero]
            exact hasDerivAt_mul_self (sys.serverDelay_valid j1).differentiableOn (hx.2 j1)
          have hin : HasDerivAt (fun ε : ℝ => aggLoad x j1 - ε) (-1) 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) (aggLoad x j1)).fun_sub (hasDerivAt_id (0 : ℝ))
          exact hg.comp 0 hin
        have hd_s2 : HasDerivAt (fun ε => serverCost sys j2 (aggLoad x j2 + ε))
            (marginalServerCost sys j2 (aggLoad x j2) * 1) 0 := by
          have hg : HasDerivAt (serverCost sys j2) (marginalServerCost sys j2 (aggLoad x j2)) (aggLoad x j2 + 0) := by
            rw [add_zero]
            exact hasDerivAt_mul_self (sys.serverDelay_valid j2).differentiableOn (hx.2 j2)
          have hin : HasDerivAt (fun ε : ℝ => aggLoad x j2 + ε) 1 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) (aggLoad x j2)).fun_add (hasDerivAt_id (0 : ℝ))
          exact hg.comp 0 hin
        have hall := ((hd_a1.fun_add hd_a2).fun_add hd_s1).fun_add hd_s2
        have hring :
            marginalAccessCost sys i j1 (x i j1) * -1 + marginalAccessCost sys i j2 (x i j2) * 1 +
            marginalServerCost sys j1 (aggLoad x j1) * -1 +
            marginalServerCost sys j2 (aggLoad x j2) * 1 =
            (marginalAccessCost sys i j2 (x i j2) + marginalServerCost sys j2 (aggLoad x j2)) -
            (marginalAccessCost sys i j1 (x i j1) + marginalServerCost sys j1 (aggLoad x j1)) := by ring
        rw [hring] at hall
        exact hall
      have hmin_h : ∀ ε, 0 < ε → ε < δ → h 0 ≤ h ε := by
        intro ε hε0 hεδ
        have hle := hmin (pert ε) (hpert_feas ε hε0 hεδ)
        linarith [h_diff_eq ε]
      have hge0 := nonneg_deriv_of_local_min_right hδ hderiv_h hmin_h
      linarith
  -- For each source `i`, since `∑ j, x i j = sys.srcRate i > 0`, pick an active `j₀` and set `α i`.
  have hex_active : ∀ i : I, ∃ j0 : J, 0 < x i j0 := by
    intro i
    by_contra hall
    push Not at hall
    have hsum0 : ∑ j : J, x i j = 0 :=
      Finset.sum_eq_zero fun j _ => le_antisymm (hall j) ((hx.1 i).2.1 j)
    linarith [(hx.1 i).1, sys.srcRate_pos i]
  choose j0 hj0 using hex_active
  refine ⟨fun i => marginalAccessCost sys i (j0 i) (x i (j0 i)) +
    marginalServerCost sys (j0 i) (aggLoad x (j0 i)), fun i j => ⟨fun hpos => ?_, fun _ => ?_⟩⟩
  · exact le_antisymm (hpair i j (j0 i) hpos) (hpair i (j0 i) j (hj0 i))
  · exact hpair i (j0 i) j (hj0 i)

/-- Section IV-B (`claim:kkt_conditions`) proved cleanly from Section IV-A convexity. -/
theorem kkt_conditions_proved (hconv : ConvexityStatement) : KKTConditionsStatement := by
  intro I J _ _ sys x hx
  have hiff := centralizedKKT_iff_wardrop sys x hx
  refine ⟨?_, hiff⟩
  rw [hiff]
  exact ⟨optimal_implies_wardrop hconv sys x, wardrop_implies_optimal hconv sys x hx⟩

end CongestionPricing.Proofs
