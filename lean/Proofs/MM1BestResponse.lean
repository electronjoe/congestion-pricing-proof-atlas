import Statements
import Routine

open Filter Topology
open scoped BigOperators

namespace CongestionPricing.Proofs

open CongestionPricing CongestionPricing.Statements CongestionPricing.Routine

/-- Auxiliary reformulation showing `mm1BestResponse μ_i p α j` equals a continuous expression
    in `α` for `0 < μ_i j`. -/
lemma mm1BestResponse_eq_max {J : Type} (μ_i p : J → ℝ) (j : J) (hμ : 0 < μ_i j) (α : ℝ) :
    mm1BestResponse μ_i p α j =
      max 0 (μ_i j - Real.sqrt (μ_i j / max (1 / μ_i j) (α - p j))) := by
  unfold mm1BestResponse
  by_cases h : α ≤ p j + 1 / μ_i j
  · rw [if_pos h]
    have hmax : max (1 / μ_i j) (α - p j) = 1 / μ_i j := max_eq_left (by linarith)
    rw [hmax]
    have hdiv : μ_i j / (1 / μ_i j) = (μ_i j) ^ 2 := by field_simp
    rw [hdiv, Real.sqrt_sq (le_of_lt hμ), sub_self, max_self]
  · rw [if_neg h]
    push Not at h
    have hmax : max (1 / μ_i j) (α - p j) = α - p j := max_eq_right (by linarith)
    rw [hmax]
    have hpos : 0 < α - p j := by
      have : 0 < 1 / μ_i j := one_div_pos.2 hμ
      linarith
    have hlt : μ_i j / (α - p j) < (μ_i j) ^ 2 := by
      rw [div_lt_iff₀ hpos]
      have h1 : 1 < μ_i j * (α - p j) := by
        have := mul_lt_mul_of_pos_left (by linarith : 1 / μ_i j < α - p j) hμ
        field_simp at this
        linarith
      nlinarith
    have hsqrt : Real.sqrt (μ_i j / (α - p j)) < μ_i j := by
      have hsq := Real.sqrt_lt_sqrt (div_nonneg (le_of_lt hμ) (le_of_lt hpos)) hlt
      rw [Real.sqrt_sq (le_of_lt hμ)] at hsq
      exact hsq
    exact (max_eq_right (by linarith)).symm

lemma mm1BestResponse_continuous {J : Type} (μ_i p : J → ℝ) (j : J) (hμ : 0 < μ_i j) :
    Continuous (fun α => mm1BestResponse μ_i p α j) := by
  have heq : (fun α => mm1BestResponse μ_i p α j) =
      fun α => max 0 (μ_i j - Real.sqrt (μ_i j / max (1 / μ_i j) (α - p j))) :=
    funext (mm1BestResponse_eq_max μ_i p j hμ)
  rw [heq]
  refine continuous_const.max (continuous_const.sub (Real.continuous_sqrt.comp ?_))
  refine continuous_const.div (continuous_const.max (continuous_id.sub continuous_const)) ?_
  intro α
  have h1 : 0 < 1 / μ_i j := one_div_pos.2 hμ
  exact ne_of_gt (lt_of_lt_of_le h1 (le_max_left _ _))

lemma mm1BestResponse_bounds {J : Type} (μ_i p : J → ℝ) (j : J) (hμ : 0 < μ_i j) (α : ℝ) :
    0 ≤ mm1BestResponse μ_i p α j ∧ mm1BestResponse μ_i p α j < μ_i j := by
  unfold mm1BestResponse
  by_cases h : α ≤ p j + 1 / μ_i j
  · rw [if_pos h]; exact ⟨le_rfl, hμ⟩
  · rw [if_neg h]
    push Not at h
    have hpos : 0 < α - p j := lt_trans (one_div_pos.2 hμ) (by linarith)
    have hdiv_pos : 0 < μ_i j / (α - p j) := div_pos hμ hpos
    have hsqrt_pos : 0 < Real.sqrt (μ_i j / (α - p j)) := Real.sqrt_pos.2 hdiv_pos
    have hlt : μ_i j / (α - p j) < (μ_i j) ^ 2 := by
      rw [div_lt_iff₀ hpos]
      have h1 : 1 < μ_i j * (α - p j) := by
        have := mul_lt_mul_of_pos_left (by linarith : 1 / μ_i j < α - p j) hμ
        field_simp at this
        linarith
      nlinarith
    have hsqrt_lt : Real.sqrt (μ_i j / (α - p j)) < μ_i j := by
      have hsq := Real.sqrt_lt_sqrt (le_of_lt hdiv_pos) hlt
      rw [Real.sqrt_sq (le_of_lt hμ)] at hsq
      exact hsq
    exact ⟨by linarith, by linarith⟩

lemma mm1BestResponse_mono {J : Type} (μ_i p : J → ℝ) (j : J) (hμ : 0 < μ_i j)
    {α₁ α₂ : ℝ} (hle : α₁ ≤ α₂) :
    mm1BestResponse μ_i p α₁ j ≤ mm1BestResponse μ_i p α₂ j := by
  rw [mm1BestResponse_eq_max μ_i p j hμ α₁, mm1BestResponse_eq_max μ_i p j hμ α₂]
  refine max_le_max le_rfl (sub_le_sub_left (Real.sqrt_le_sqrt ?_) _)
  have hpos1 : 0 < max (1 / μ_i j) (α₁ - p j) :=
    lt_of_lt_of_le (one_div_pos.2 hμ) (le_max_left _ _)
  exact div_le_div_of_nonneg_left (le_of_lt hμ) hpos1 (max_le_max le_rfl (by linarith))

lemma mm1BestResponse_strictMono_above {J : Type} (μ_i p : J → ℝ) (j : J) (hμ : 0 < μ_i j)
    {α₁ α₂ : ℝ} (h1 : p j + 1 / μ_i j ≤ α₁) (hlt : α₁ < α₂) :
    mm1BestResponse μ_i p α₁ j < mm1BestResponse μ_i p α₂ j := by
  have h2 : p j + 1 / μ_i j < α₂ := lt_of_le_of_lt h1 hlt
  have hpos2 : 0 < α₂ - p j := lt_trans (one_div_pos.2 hμ) (by linarith)
  have hdiv_pos2 : 0 < μ_i j / (α₂ - p j) := div_pos hμ hpos2
  unfold mm1BestResponse
  rw [if_neg (not_le.2 h2)]
  by_cases heq : α₁ ≤ p j + 1 / μ_i j
  · rw [if_pos heq]
    have hlt_sq : μ_i j / (α₂ - p j) < (μ_i j) ^ 2 := by
      rw [div_lt_iff₀ hpos2]
      have hprod : 1 < μ_i j * (α₂ - p j) := by
        have := mul_lt_mul_of_pos_left (by linarith : 1 / μ_i j < α₂ - p j) hμ
        field_simp at this
        linarith
      nlinarith
    have hsq := Real.sqrt_lt_sqrt (le_of_lt hdiv_pos2) hlt_sq
    rw [Real.sqrt_sq (le_of_lt hμ)] at hsq
    linarith
  · rw [if_neg heq]
    push Not at heq
    have hpos1 : 0 < α₁ - p j := lt_trans (one_div_pos.2 hμ) (by linarith)
    have hdiv_lt : μ_i j / (α₂ - p j) < μ_i j / (α₁ - p j) :=
      div_lt_div_of_pos_left hμ hpos1 (by linarith)
    have hsq := Real.sqrt_lt_sqrt (le_of_lt hdiv_pos2) hdiv_lt
    linarith

/-- Section IV-D (`claim:mm1_br`):
    Closed-form M/M/1 source best response and unique conservation multiplier. -/
theorem mm1_br_proved : MM1BestResponseStatement := by
  intro J _ _ lam_i μ_i p hlam hμ hcap
  let α₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j => p j + 1 / μ_i j)
  let S : ℝ → ℝ := fun α => ∑ j : J, mm1BestResponse μ_i p α j
  -- Pick a server `j₀` achieving `α₀`.
  have hex_j0 : ∃ j₀ : J, p j₀ + 1 / μ_i j₀ = α₀ := by
    obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => p j + 1 / μ_i j)
    exact ⟨j₀, hj₀.symm⟩
  rcases hex_j0 with ⟨j₀, hj₀⟩
  -- `S α₀ = 0`.
  have hS0 : S α₀ = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold mm1BestResponse
    have hle : α₀ ≤ p j + 1 / μ_i j := Finset.inf'_le _ (Finset.mem_univ j)
    rw [if_pos hle]
  -- `S` is strictly increasing on `[α₀, ∞)`.
  have hS_strict : ∀ α₁ α₂, α₀ ≤ α₁ → α₁ < α₂ → S α₁ < S α₂ := by
    intro α₁ α₂ hα₁ hlt
    refine Finset.sum_lt_sum (fun j _ => mm1BestResponse_mono μ_i p j (hμ j) (le_of_lt hlt)) ?_
    refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
    exact mm1BestResponse_strictMono_above μ_i p j₀ (hμ j₀) (by linarith) hlt
  -- Find `α_hi > α₀` with `lam_i ≤ S α_hi`.
  have hcard_pos : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  let δ : ℝ := (∑ j : J, μ_i j - lam_i) / (Fintype.card J : ℝ)
  have hδ : 0 < δ := div_pos (by linarith) hcard_pos
  let α_hi : ℝ := max (α₀ + 1)
    (Finset.univ.sup' Finset.univ_nonempty (fun j => p j + 1 / μ_i j + μ_i j / δ ^ 2 + 1))
  have hα_hi_gt : α₀ < α_hi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hS_hi : lam_i ≤ S α_hi := by
    have hterm : ∀ j : J, μ_i j - δ ≤ mm1BestResponse μ_i p α_hi j := by
      intro j
      have hsup : p j + 1 / μ_i j + μ_i j / δ ^ 2 + 1 ≤ α_hi :=
        le_trans (Finset.le_sup' (fun j => p j + 1 / μ_i j + μ_i j / δ ^ 2 + 1) (Finset.mem_univ j))
          (le_max_right _ _)
      have hμδ_nonneg : 0 ≤ μ_i j / δ ^ 2 := div_nonneg (le_of_lt (hμ j)) (sq_nonneg δ)
      have hgt : p j + 1 / μ_i j < α_hi := by linarith
      unfold mm1BestResponse
      rw [if_neg (not_le.2 hgt)]
      have hpos : 0 < α_hi - p j := lt_trans (one_div_pos.2 (hμ j)) (by linarith)
      have hdiv_le : μ_i j / (α_hi - p j) ≤ δ ^ 2 := by
        rw [div_le_iff₀ hpos]
        have h1 : μ_i j / δ ^ 2 < α_hi - p j := by
          have : 0 < 1 / μ_i j := one_div_pos.2 (hμ j)
          linarith
        have h2 := mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hδ)
        have hδ2 : δ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hδ)
        have h3 : δ ^ 2 * (μ_i j / δ ^ 2) = μ_i j := by field_simp
        linarith
      have hsqrt_le : Real.sqrt (μ_i j / (α_hi - p j)) ≤ δ := by
        have hsq := Real.sqrt_le_sqrt hdiv_le
        rw [Real.sqrt_sq (le_of_lt hδ)] at hsq
        exact hsq
      linarith
    have hsum_ge : ∑ j : J, (μ_i j - δ) ≤ S α_hi := Finset.sum_le_sum fun j _ => hterm j
    have hsum_eq : ∑ j : J, (μ_i j - δ) = lam_i := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hne : (Fintype.card J : ℝ) ≠ 0 := ne_of_gt hcard_pos
      dsimp only [δ]
      field_simp
      ring
    linarith
  -- Apply Intermediate Value Theorem on `[α₀, α_hi]`.
  have hS_cont : Continuous S :=
    continuous_finsetSum _ fun j _ => mm1BestResponse_continuous μ_i p j (hμ j)
  have hmem : lam_i ∈ Set.Icc (S α₀) (S α_hi) := ⟨by linarith, hS_hi⟩
  rcases intermediate_value_Icc (le_of_lt hα_hi_gt) hS_cont.continuousOn hmem with
    ⟨α, hα_mem, hSα⟩
  have hα_gt : α₀ < α := by
    rcases eq_or_lt_of_le hα_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  -- Optimality of `mm1BestResponse μ_i p α` via first-order convexity of `mm1_cost`.
  have hopt : ∀ yi : J → ℝ,
      (∑ j : J, yi j = lam_i) → (∀ j : J, 0 ≤ yi j) → (∀ j : J, yi j < μ_i j) →
      ∑ j : J, (mm1BestResponse μ_i p α j * mm1Delay (μ_i j) (mm1BestResponse μ_i p α j) +
          p j * mm1BestResponse μ_i p α j) ≤
        ∑ j : J, (yi j * mm1Delay (μ_i j) (yi j) + p j * yi j) := by
    intro yi hyi_sum hyi0 hyi_lt
    set xi := mm1BestResponse μ_i p α
    have hxi_b : ∀ j, 0 ≤ xi j ∧ xi j < μ_i j := fun j => mm1BestResponse_bounds μ_i p j (hμ j) α
    have hterm : ∀ j : J,
        (μ_i j / (μ_i j - xi j) ^ 2 + p j) * (yi j - xi j) ≤
          (yi j * mm1Delay (μ_i j) (yi j) + p j * yi j) -
          (xi j * mm1Delay (μ_i j) (xi j) + p j * xi j) := by
      intro j
      have hcv := convexOn_first_order (mm1_cost_convexOn (μ_i j))
        ⟨(hxi_b j).1, (hxi_b j).2⟩ ⟨hyi0 j, hyi_lt j⟩ (mm1_cost_hasDerivAt (hxi_b j).2)
      unfold mm1Delay
      linarith
    have hsum_le :
        (∑ j : J, (μ_i j / (μ_i j - xi j) ^ 2 + p j) * (yi j - xi j)) ≤
        (∑ j : J, (yi j * mm1Delay (μ_i j) (yi j) + p j * yi j)) -
        (∑ j : J, (xi j * mm1Delay (μ_i j) (xi j) + p j * xi j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => hterm j
    have hnonneg : 0 ≤ ∑ j : J, (μ_i j / (μ_i j - xi j) ^ 2 + p j) * (yi j - xi j) := by
      have hzero : α * ∑ j : J, (yi j - xi j) = 0 := by
        have hxi_sum : ∑ j : J, xi j = lam_i := hSα
        rw [Finset.sum_sub_distrib, hyi_sum, hxi_sum, sub_self, mul_zero]
      have hshift :
          (∑ j : J, (μ_i j / (μ_i j - xi j) ^ 2 + p j) * (yi j - xi j)) =
          (∑ j : J, (μ_i j / (μ_i j - xi j) ^ 2 + p j - α) * (yi j - xi j)) := by
        have hexp :
            (∑ j : J, (μ_i j / (μ_i j - xi j) ^ 2 + p j - α) * (yi j - xi j)) =
            (∑ j : J, (μ_i j / (μ_i j - xi j) ^ 2 + p j) * (yi j - xi j)) -
            α * ∑ j : J, (yi j - xi j) := by
          calc (∑ j : J, (μ_i j / (μ_i j - xi j) ^ 2 + p j - α) * (yi j - xi j))
              = ∑ j : J, ((μ_i j / (μ_i j - xi j) ^ 2 + p j) * (yi j - xi j) -
                  α * (yi j - xi j)) := Finset.sum_congr rfl fun j _ => sub_mul _ _ _
            _ = (∑ j : J, (μ_i j / (μ_i j - xi j) ^ 2 + p j) * (yi j - xi j)) -
                  ∑ j : J, α * (yi j - xi j) := Finset.sum_sub_distrib _ _
            _ = (∑ j : J, (μ_i j / (μ_i j - xi j) ^ 2 + p j) * (yi j - xi j)) -
                  α * ∑ j : J, (yi j - xi j) := by rw [← Finset.mul_sum]
        linarith
      rw [hshift]
      refine Finset.sum_nonneg fun j _ => ?_
      by_cases hcase : α ≤ p j + 1 / μ_i j
      · have hxi0 : xi j = 0 := by dsimp only [xi, mm1BestResponse]; rw [if_pos hcase]
        rw [hxi0, sub_zero, sub_zero]
        have hmu_ne : μ_i j ≠ 0 := ne_of_gt (hμ j)
        have hsimp : μ_i j / (μ_i j) ^ 2 = 1 / μ_i j := by field_simp
        rw [hsimp]
        exact mul_nonneg (by linarith) (hyi0 j)
      · push Not at hcase
        have hxi_eq : xi j = μ_i j - Real.sqrt (μ_i j / (α - p j)) := by
          dsimp only [xi, mm1BestResponse]; rw [if_neg (not_le.2 hcase)]
        have hpos : 0 < α - p j := lt_trans (one_div_pos.2 (hμ j)) (by linarith)
        have hsq : (μ_i j - xi j) ^ 2 = μ_i j / (α - p j) := by
          rw [hxi_eq, sub_sub_cancel]
          exact Real.sq_sqrt (div_nonneg (le_of_lt (hμ j)) (le_of_lt hpos))
        have hmc : μ_i j / (μ_i j - xi j) ^ 2 + p j = α := by
          rw [hsq]
          have hμne : μ_i j ≠ 0 := ne_of_gt (hμ j)
          have hpos_ne : α - p j ≠ 0 := ne_of_gt hpos
          field_simp
          ring
        rw [hmc, sub_self, zero_mul]
    linarith
  refine ⟨α, ⟨hα_gt, hSα, fun j => (mm1BestResponse_bounds μ_i p j (hμ j) α).1,
      fun j => (mm1BestResponse_bounds μ_i p j (hμ j) α).2, hopt⟩, ?_⟩
  intro α' hα'
  rcases hα' with ⟨hα'_gt, hSα', _, _, _⟩
  rcases lt_trichotomy α' α with hlt | heq | hgt
  · have := hS_strict α' α (le_of_lt hα'_gt) hlt; linarith
  · exact heq
  · have := hS_strict α α' (le_of_lt hα_gt) hgt; linarith

end CongestionPricing.Proofs
