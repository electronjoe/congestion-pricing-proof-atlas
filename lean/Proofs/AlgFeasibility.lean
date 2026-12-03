import Statements

open scoped BigOperators

namespace CongestionPricing.Proofs

open CongestionPricing CongestionPricing.Statements

/-- Section IV-F (`claim:alg_feasibility`):
    Each common-step damped update of Algorithm 1 preserves source flow conservation,
    nonnegativity, strict access capacities, and server capacity margins `Λ_j ≤ μ_j - δ_s`. -/
theorem alg_feasibility_proved : AlgFeasibilityStatement := by
  intro I J _ _ _ sys δ_s η x x_br hδ hη0 hη1 hx hmargin hbr
  dsimp only
  set s := algCommonStep sys.serverCap δ_s η x x_br
  have hsj_nonneg : ∀ j : J,
      0 ≤ algServerStepBound (sys.serverCap j) δ_s (aggLoad x j) η
        (aggLoad x_br j - aggLoad x j) := by
    intro j
    unfold algServerStepBound
    split_ifs with hΔ
    · norm_num
    · push Not at hΔ
      refine le_min (by norm_num) ?_
      exact div_nonneg (by linarith [hmargin j]) (mul_nonneg (le_of_lt hη0) (le_of_lt hΔ))
  have hsj_le_one : ∀ j : J,
      algServerStepBound (sys.serverCap j) δ_s (aggLoad x j) η
        (aggLoad x_br j - aggLoad x j) ≤ 1 := by
    intro j
    unfold algServerStepBound
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hs0 : 0 ≤ s := by
    refine Finset.le_inf' Finset.univ_nonempty _ fun j _ => hsj_nonneg j
  have hs1 : s ≤ 1 := by
    obtain ⟨j₀⟩ := ‹Nonempty J›
    exact le_trans (Finset.inf'_le _ (Finset.mem_univ j₀)) (hsj_le_one j₀)
  have hηs0 : 0 ≤ η * s := mul_nonneg (le_of_lt hη0) hs0
  have hηs1 : η * s ≤ 1 := by nlinarith
  have h1m : 0 ≤ 1 - η * s := by linarith
  have hnext_agg : ∀ j : J,
      aggLoad (algNextRouting η s x x_br) j =
        aggLoad x j + (η * s) * (aggLoad x_br j - aggLoad x j) := by
    intro j
    unfold aggLoad algNextRouting
    have hrew : ∀ i : I,
        (1 - η * s) * x i j + η * s * x_br i j = x i j + η * s * (x_br i j - x i j) := by
      intro i; ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hnext_margin : ∀ j : J,
      aggLoad (algNextRouting η s x x_br) j ≤ sys.serverCap j - δ_s := by
    intro j
    rw [hnext_agg j]
    set Δj := aggLoad x_br j - aggLoad x j
    by_cases hΔ : Δj ≤ 0
    · have : η * s * Δj ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hηs0 hΔ
      linarith [hmargin j]
    · push Not at hΔ
      have hs_le : s ≤ (sys.serverCap j - δ_s - aggLoad x j) / (η * Δj) := by
        have hinf : s ≤ algServerStepBound (sys.serverCap j) δ_s (aggLoad x j) η Δj :=
          Finset.inf'_le _ (Finset.mem_univ j)
        unfold algServerStepBound at hinf
        rw [if_neg (not_le.2 hΔ)] at hinf
        exact le_trans hinf (min_le_right _ _)
      have hpos : 0 < η * Δj := mul_pos hη0 hΔ
      have hmul : s * (η * Δj) ≤ sys.serverCap j - δ_s - aggLoad x j :=
        (le_div_iff₀ hpos).1 hs_le
      linarith
  refine ⟨hs0, hs1, ⟨fun i => ?_, fun j => by linarith [hnext_margin j]⟩, hnext_margin⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold algNextRouting
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hx.1 i).1, (hbr i).1]
    ring
  · intro j
    unfold algNextRouting
    exact add_nonneg (mul_nonneg h1m ((hx.1 i).2.1 j)) (mul_nonneg hηs0 ((hbr i).2.1 j))
  · intro j
    unfold algNextRouting
    have hlt1 : x i j < sys.accessCap i j := (hx.1 i).2.2 j
    have hlt2 : x_br i j < sys.accessCap i j := (hbr i).2.2 j
    have hmax : max (x i j) (x_br i j) < sys.accessCap i j := max_lt hlt1 hlt2
    nlinarith [le_max_left (x i j) (x_br i j), le_max_right (x i j) (x_br i j)]

end CongestionPricing.Proofs
