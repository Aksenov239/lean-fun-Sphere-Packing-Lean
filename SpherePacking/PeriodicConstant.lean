/-
Copyright (c) 2026 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/
import Mathlib

import SpherePacking.Basic.PeriodicPacking

/-!
# Periodic Sphere Packing Constant Equals Sphere Packing Constant

This file proves that the periodic sphere packing constant equals the sphere packing constant.

The proof follows Junyan Xu's argument:
Given an arbitrary packing P of upper density Δ and an arbitrary ε > 0, we produce a periodic
packing with density at least Δ - ε.

## Main Results

* `periodic_constant_eq_constant`: The periodic sphere packing constant equals the sphere packing
  constant in any dimension d > 0.

## Proof Outline

1. Choose ℓ > 0 such that ((ℓ-4r)^d / ℓ^d) > 1 - ε/3 (to handle balls not fully in a hypercube)
2. Choose R₀ > 0 such that the "boundary ratio" is small
3. Find R > R₀ such that the finite density in B(0,R) is close to the upper density
4. Cover space with hypercubes of side length ℓ
5. Show some hypercube has high density
6. Restrict to balls completely contained in that hypercube to get a periodic packing

-/

open scoped ENNReal Pointwise
open BigOperators MeasureTheory Metric EuclideanSpace Module Set Filter Topology

variable {d : ℕ}

/-! ### Auxiliary Lemmas on Volumes and Ratios -/

/-- Given ε > 0 and r > 0, there exists ℓ > 0 such that the volume ratio ((ℓ-4r)^d / ℓ^d)
is greater than 1 - ε. This ensures that excluding balls not fully contained in a hypercube
doesn't decrease density by more than ε. -/
lemma exists_ell_volume_ratio_close_to_one {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hd : 0 < d) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ 1 - ε < ((ℓ - 4 * r) / ℓ) ^ d := by
  -- We need ((ℓ - 4r) / ℓ)^d > 1 - ε, i.e., (1 - 4r/ℓ)^d > 1 - ε
  -- As ℓ → ∞, (1 - 4r/ℓ)^d → 1, so for large enough ℓ the inequality holds
  by_cases hε1 : ε ≥ 1
  · -- If ε ≥ 1, then 1 - ε ≤ 0, and any positive ratio works
    use 8 * r
    constructor
    · linarith
    · have h1 : (0 : ℝ) < ((8 * r - 4 * r) / (8 * r)) ^ d := by
        apply pow_pos
        apply div_pos <;> linarith
      linarith
  · push_neg at hε1
    -- ε < 1, so we need more care
    -- Use ℓ = 8r * d / ε to ensure 4r/ℓ = ε/(2d) which gives extra slack
    let ℓ := 8 * r * d / ε
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hℓ_pos : 0 < ℓ := by
      apply div_pos _ hε
      apply mul_pos (mul_pos _ hr) hd_pos
      linarith
    use ℓ
    constructor
    · exact hℓ_pos
    · -- We have (ℓ - 4r)/ℓ = 1 - 4r/ℓ = 1 - ε/(2d)
      have h4r_over_ℓ : 4 * r / ℓ = ε / (2 * d) := by
        change 4 * r / (8 * r * d / ε) = ε / (2 * d)
        field_simp [hd_pos.ne']
        ring
      have h_ratio : (ℓ - 4 * r) / ℓ = 1 - ε / (2 * d) := by
        have h1 : (ℓ - 4 * r) / ℓ = 1 - 4 * r / ℓ := by
          field_simp [hℓ_pos.ne']
        rw [h1, h4r_over_ℓ]
      rw [h_ratio]
      -- Now show (1 - ε/(2d))^d > 1 - ε using Bernoulli: (1+x)^n ≥ 1 + nx for x ≥ -2
      -- With x = -ε/(2d), we get (1 - ε/(2d))^d ≥ 1 - d · ε/(2d) = 1 - ε/2 > 1 - ε
      have h2d_pos : (0 : ℝ) < 2 * d := by positivity
      have hx_bound : -2 ≤ -(ε / (2 * d)) := by
        simp only [neg_le_neg_iff]
        have h1 : ε / (2 * d) ≤ 1 := by
          rw [div_le_one h2d_pos]
          have : ε ≤ 2 * d := by
            calc ε ≤ 1 := le_of_lt hε1
              _ ≤ 2 := by norm_num
              _ ≤ 2 * d := le_mul_of_one_le_right (by norm_num) (Nat.one_le_cast.mpr hd)
          exact this
        linarith
      have h_bernoulli : (1 - ε / (2 * d)) ^ d ≥ 1 - ε / 2 := by
        have hb := one_add_mul_le_pow hx_bound d
        simp only [sub_eq_add_neg] at hb ⊢
        have h_eq : (1 : ℝ) + d * -(ε / (2 * d)) = 1 - ε / 2 := by
          field_simp
          ring
        rw [h_eq] at hb
        exact hb
      calc 1 - ε < 1 - ε / 2 := by linarith
        _ ≤ (1 - ε / (2 * d)) ^ d := h_bernoulli

/-- For large enough R, the "boundary region" B(0, R + √d·ℓ) \ B(0, R - √d·ℓ) has volume
that is small compared to B(0, R). -/
lemma exists_R₀_boundary_ratio_small {ε ℓ : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ) (hd : 0 < d) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ < R →
      ((R + Real.sqrt d * ℓ) ^ d - (R - Real.sqrt d * ℓ) ^ d) / R ^ d < ε := by
  -- As R → ∞, ((R + c)^d - (R - c)^d) / R^d → 0 for any constant c
  -- We rewrite as (1 + c/R)^d - (1 - c/R)^d and show this → 0
  let c := Real.sqrt d * ℓ
  have hc : 0 ≤ c := by positivity
  -- For the bound, we use that (1+x)^d - (1-x)^d ≤ 2d*x*2^(d-1) for 0 ≤ x ≤ 1
  -- This comes from the binomial expansion: only odd terms survive, and sum of odd binomial
  -- coefficients is 2^(d-1).
  -- So we need R such that 2d * (c/R) * 2^(d-1) < ε, i.e., R > d * c * 2^d / ε
  let bound := d * c * 2 ^ d / ε
  use max (2 * c + 1) (bound + 1)
  constructor
  · positivity
  · intro R hR
    have hR_pos : 0 < R := by
      calc 0 < 2 * c + 1 := by positivity
        _ ≤ max (2 * c + 1) (bound + 1) := le_max_left _ _
        _ < R := hR
    have hR_2c : R > 2 * c := by
      calc R > max (2 * c + 1) (bound + 1) := hR
        _ ≥ 2 * c + 1 := le_max_left _ _
        _ > 2 * c := by linarith
    have hR_bound : R > bound := by
      calc R > max (2 * c + 1) (bound + 1) := hR
        _ ≥ bound + 1 := le_max_right _ _
        _ > bound := by linarith
    -- Transform to (1 + c/R)^d - (1 - c/R)^d
    have hRne : R ≠ 0 := hR_pos.ne'
    have hRpow : R ^ d ≠ 0 := pow_ne_zero d hRne
    have h_Rmc_pos : 0 < R - c := by linarith
    have hrw : ((R + c) ^ d - (R - c) ^ d) / R ^ d = (1 + c / R) ^ d - (1 - c / R) ^ d := by
      have h1 : (R + c) ^ d / R ^ d = (1 + c / R) ^ d := by
        rw [div_eq_iff hRpow, ← mul_pow]
        congr 1
        field_simp
      have h2 : (R - c) ^ d / R ^ d = (1 - c / R) ^ d := by
        rw [div_eq_iff hRpow, ← mul_pow]
        congr 1
        field_simp
      rw [sub_div, h1, h2]
    rw [hrw]
    -- Now we need (1 + c/R)^d - (1 - c/R)^d < ε
    -- Since c/R < 1/2 (from R > 2c), both bases are positive
    let x := c / R
    have hx_pos : 0 ≤ x := by positivity
    have hx_lt_half : x < 1 / 2 := by
      simp only [x]
      have h2pos : (0 : ℝ) < 2 := by norm_num
      rw [div_lt_div_iff₀ hR_pos h2pos]
      linarith
    have hx_lt_one : x < 1 := by linarith
    -- Use: (1+x)^d - (1-x)^d ≤ 2*d*x * (1+x)^(d-1) for x ≥ 0
    -- For x < 1/2, (1+x)^(d-1) < (3/2)^(d-1) ≤ 2^(d-1)
    -- So (1+x)^d - (1-x)^d < d * x * 2^d
    -- We use a direct estimate via the mean value theorem interpretation
    -- or binomial bounds. For simplicity, we use the crude bound:
    -- (1+x)^d ≤ (1+x)^d and (1-x)^d ≥ (1-x)^d with explicit computation.
    --
    -- Actually, let's use a cleaner approach: show that for x = c/R < 1/2,
    -- (1+x)^d - (1-x)^d ≤ 2d*x*(3/2)^(d-1) < 2d*x*2^(d-1) = d*x*2^d
    -- Then d*x*2^d = d*(c/R)*2^d < ε when R > d*c*2^d/ε
    have hsmall : d * x * 2 ^ d < ε := by
      simp only [x]
      have h1 : d * (c / R) * 2 ^ d = d * c * 2 ^ d / R := by ring
      rw [h1, div_lt_iff₀ hR_pos]
      calc d * c * 2 ^ d = (d * c * 2 ^ d / ε) * ε := by field_simp
        _ = bound * ε := by simp only [bound]
        _ < R * ε := by nlinarith
        _ = ε * R := by ring
    -- Now we need to show (1+x)^d - (1-x)^d ≤ d * x * 2^d
    -- This follows from the mean value theorem: for f(t) = t^d, we have
    -- f(1+x) - f(1-x) = f'(ξ) * 2x for some ξ ∈ (1-x, 1+x)
    -- Since x < 1/2, we have ξ < 3/2 < 2, so f'(ξ) = d * ξ^(d-1) < d * 2^(d-1)
    -- Thus (1+x)^d - (1-x)^d ≤ 2x * d * 2^(d-1) = d * x * 2^d
    have h_binomial_bound : (1 + x) ^ d - (1 - x) ^ d ≤ d * x * 2 ^ d := by
      have hx_nn : 0 ≤ x := by positivity
      have h1mx_nn : 0 ≤ 1 - x := by linarith
      have h1px_le_2 : 1 + x ≤ 2 := by linarith
      have h1mx_pos : 0 < 1 - x := by linarith
      have h1px_pos : 0 < 1 + x := by linarith
      -- For d = 0, both sides are 0
      by_cases hd0 : d = 0
      · simp [hd0]
      -- For d > 0, use convexity of t^d for t > 0
      have hd_pos' : 0 < d := Nat.pos_of_ne_zero hd0
      -- Case split on x = 0
      by_cases hx0 : x = 0
      · simp [hx0]
      have hx_pos : 0 < x := hx_nn.lt_of_ne' hx0
      -- Use convexity: for convex f, (f(b) - f(a))/(b-a) ≤ f'(b)
      -- Here f(t) = t^d, a = 1-x, b = 1+x, so (f(1+x) - f(1-x))/(2x) ≤ d*(1+x)^(d-1)
      -- Hence f(1+x) - f(1-x) ≤ 2x * d * (1+x)^(d-1) ≤ 2x * d * 2^(d-1) = d * x * 2^d
      have h_slope_bound : ((1 + x) ^ d - (1 - x) ^ d) / (2 * x) ≤ d * (1 + x) ^ (d - 1) := by
        -- Use ConvexOn.slope_le_deriv: slope f x y ≤ deriv f y for x < y, convex f
        -- slope (fun t => t^d) (1-x) (1+x) = ((1+x)^d - (1-x)^d) / (2x)
        -- deriv (fun t => t^d) (1+x) = d * (1+x)^(d-1)
        let f := fun t : ℝ => t ^ d
        have hconv : ConvexOn ℝ (Set.Ici 0) f := convexOn_pow d
        have h1mx_in : 1 - x ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr h1mx_nn
        have h1px_in : 1 + x ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
        have hlt : 1 - x < 1 + x := by linarith
        have hf_diff : DifferentiableAt ℝ f (1 + x) := differentiableAt_pow d
        have hderiv : deriv f (1 + x) = d * (1 + x) ^ (d - 1) := by
          simp only [f]
          rw [deriv_fun_pow differentiableAt_id d, deriv_id'', mul_one]
        -- slope f (1-x) (1+x) ≤ deriv f (1+x)
        have hslope_le := ConvexOn.slope_le_deriv hconv h1mx_in h1px_in hlt hf_diff
        -- slope f (1-x) (1+x) = (f (1+x) - f (1-x)) / ((1+x) - (1-x)) = ((1+x)^d - (1-x)^d) / (2x)
        simp only [slope, vsub_eq_sub, f] at hslope_le
        -- Convert (1+x - (1-x))⁻¹ • ((1+x)^d - (1-x)^d) to ((1+x)^d - (1-x)^d) / (2x)
        have h2x_eq : (1 + x - (1 - x)) = 2 * x := by ring
        have h2x_pos : 0 < 2 * x := by linarith
        rw [h2x_eq, hderiv, smul_eq_mul, inv_mul_le_iff₀ h2x_pos] at hslope_le
        -- Now hslope_le says (1 + x) ^ d - (1 - x) ^ d ≤ 2 * x * (d * (1 + x) ^ (d - 1))
        calc ((1 + x) ^ d - (1 - x) ^ d) / (2 * x)
            ≤ (2 * x * (d * (1 + x) ^ (d - 1))) / (2 * x) := by
                apply div_le_div_of_nonneg_right hslope_le h2x_pos.le
          _ = d * (1 + x) ^ (d - 1) := by field_simp
      -- Now multiply both sides by 2x
      have h1 : (1 + x) ^ d - (1 - x) ^ d ≤ 2 * x * (d * (1 + x) ^ (d - 1)) := by
        have h2x_pos : 0 < 2 * x := by linarith
        calc (1 + x) ^ d - (1 - x) ^ d
            = ((1 + x) ^ d - (1 - x) ^ d) / (2 * x) * (2 * x) := by field_simp
          _ ≤ d * (1 + x) ^ (d - 1) * (2 * x) := by
              apply mul_le_mul_of_nonneg_right h_slope_bound (le_of_lt h2x_pos)
          _ = 2 * x * (d * (1 + x) ^ (d - 1)) := by ring
      -- Now bound (1+x)^(d-1) ≤ 2^(d-1)
      calc (1 + x) ^ d - (1 - x) ^ d
          ≤ 2 * x * (d * (1 + x) ^ (d - 1)) := h1
        _ ≤ 2 * x * (d * 2 ^ (d - 1)) := by
            have hpow : (1 + x) ^ (d - 1) ≤ 2 ^ (d - 1) :=
              pow_le_pow_left₀ h1px_pos.le h1px_le_2 (d - 1)
            have h2x_nn : 0 ≤ 2 * x := by linarith
            have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
            have hd1x : 0 ≤ d * (1 + x) ^ (d - 1) := by positivity
            have hd2 : 0 ≤ d * 2 ^ (d - 1) := by positivity
            apply mul_le_mul_of_nonneg_left _ h2x_nn
            exact mul_le_mul_of_nonneg_left hpow hd_nn
        _ = d * x * (2 * 2 ^ (d - 1)) := by ring
        _ = d * x * 2 ^ d := by
            congr 1
            cases d with
            | zero => simp at hd0
            | succ n => simp [pow_succ]; ring
    calc (1 + x) ^ d - (1 - x) ^ d ≤ d * x * 2 ^ d := h_binomial_bound
      _ < ε := hsmall

/-! ### Hypercube Covering -/

/-- A hypercube of side length ℓ centered at origin, shifted by a lattice vector. -/
def hypercube (ℓ : ℝ) (n : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, (n i : ℝ) * ℓ ≤ x i ∧ x i < ((n i : ℝ) + 1) * ℓ}

/-- The hypercubes form a disjoint cover of ℝ^d. -/
lemma hypercubes_pairwise_disjoint {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Pairwise fun n m : Fin d → ℤ => Disjoint (hypercube ℓ n) (hypercube ℓ m) := by
  intro n m hnm
  rw [Set.disjoint_left]
  intro x hxn hxm
  simp only [hypercube, Set.mem_setOf_eq] at hxn hxm
  -- Since n ≠ m, there exists some coordinate i where they differ
  have hne : ∃ i, n i ≠ m i := by
    by_contra h
    push_neg at h
    exact hnm (funext h)
  obtain ⟨i, hi⟩ := hne
  -- At coordinate i, x must be in disjoint half-open intervals
  have hn := hxn i
  have hm := hxm i
  -- n i ≠ m i, so either n i < m i or m i < n i
  rcases lt_trichotomy (n i) (m i) with hlt | heq | hgt
  · -- n i < m i means n i + 1 ≤ m i
    have h1 : (n i : ℝ) + 1 ≤ m i := by exact_mod_cast Int.add_one_le_of_lt hlt
    have h2 : x i < ((n i : ℝ) + 1) * ℓ := hn.2
    have h3 : (m i : ℝ) * ℓ ≤ x i := hm.1
    have h4 : ((n i : ℝ) + 1) * ℓ ≤ (m i : ℝ) * ℓ := by nlinarith
    linarith
  · exact hi heq
  · -- m i < n i means m i + 1 ≤ n i
    have h1 : (m i : ℝ) + 1 ≤ n i := by exact_mod_cast Int.add_one_le_of_lt hgt
    have h2 : x i < ((m i : ℝ) + 1) * ℓ := hm.2
    have h3 : (n i : ℝ) * ℓ ≤ x i := hn.1
    have h4 : ((m i : ℝ) + 1) * ℓ ≤ (n i : ℝ) * ℓ := by nlinarith
    linarith

/-- Every point lies in exactly one hypercube. -/
lemma mem_hypercube_unique {ℓ : ℝ} (hℓ : 0 < ℓ) (x : EuclideanSpace ℝ (Fin d)) :
    ∃! n : Fin d → ℤ, x ∈ hypercube ℓ n := by
  -- The unique n is given by n i = ⌊x i / ℓ⌋
  use fun i => ⌊x i / ℓ⌋
  constructor
  · -- Show x ∈ hypercube ℓ (fun i => ⌊x i / ℓ⌋)
    simp only [hypercube, Set.mem_setOf_eq]
    intro i
    constructor
    · -- ⌊x i / ℓ⌋ * ℓ ≤ x i
      have h := Int.floor_le (x i / ℓ)
      calc (⌊x i / ℓ⌋ : ℝ) * ℓ ≤ (x i / ℓ) * ℓ := by nlinarith
        _ = x i := by field_simp
    · -- x i < (⌊x i / ℓ⌋ + 1) * ℓ
      have h := Int.lt_floor_add_one (x i / ℓ)
      calc x i = (x i / ℓ) * ℓ := by field_simp
        _ < (⌊x i / ℓ⌋ + 1) * ℓ := by nlinarith
  · -- Uniqueness
    intro m hm
    simp only [hypercube, Set.mem_setOf_eq] at hm
    ext i
    have hmi := hm i
    -- m i * ℓ ≤ x i < (m i + 1) * ℓ
    -- This implies m i = ⌊x i / ℓ⌋
    have h1 : (m i : ℝ) ≤ x i / ℓ := by
      rw [le_div_iff₀ hℓ]
      exact hmi.1
    have h2 : x i / ℓ < (m i : ℝ) + 1 := by
      rw [div_lt_iff₀ hℓ]
      exact hmi.2
    exact (Int.floor_eq_iff.mpr ⟨h1, h2⟩).symm

/-- Hypercubes are bounded sets. -/
lemma hypercube_isBounded {ℓ : ℝ} (hℓ : 0 < ℓ) (n : Fin d → ℤ) :
    Bornology.IsBounded (hypercube ℓ n) := by
  -- A hypercube is bounded since it's contained in a product of bounded intervals
  -- Each coordinate is in [n i * ℓ, (n i + 1) * ℓ), so points have bounded norm
  rw [Metric.isBounded_iff_subset_ball 0]
  -- For any x in the hypercube, each |x i| is bounded by (|n i| + 1) * ℓ
  by_cases hd : d = 0
  · -- If d = 0, the hypercube is a singleton (empty product), which is bounded
    subst hd
    use 1
    intro x _
    simp [Metric.mem_ball, EuclideanSpace.norm_eq]
  · -- If d > 0, we have nonempty Fin d
    haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    -- Get a bound M on |n i| for all i
    let M₀ : ℤ := Finset.univ.sup' Finset.univ_nonempty (fun i => |n i|)
    let M : ℤ := M₀ + 2  -- Add 2 so M + 1 > |n i| + 1 for all i
    use Real.sqrt d * M * ℓ + 1
    intro x hx
    simp only [hypercube, Set.mem_setOf_eq] at hx
    simp only [Metric.mem_ball, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    -- Show √(∑ |x i|²) < √d * M * ℓ + 1
    have hM_pos : (0 : ℤ) < M := by
      simp only [M, M₀]
      have h0 : (0 : ℤ) ≤ |n ⟨0, Nat.pos_of_ne_zero hd⟩| := abs_nonneg _
      have hle : |n ⟨0, Nat.pos_of_ne_zero hd⟩| ≤ M₀ :=
        Finset.le_sup' (fun i => |n i|) (Finset.mem_univ _)
      omega
    have hbound : ∀ i, |x i| < M * ℓ := by
      intro i
      have hxi := hx i
      have hni : |n i| ≤ M₀ := Finset.le_sup' (fun i => |n i|) (Finset.mem_univ i)
      have hni_hi : n i ≤ M₀ := le_trans (le_abs_self (n i)) hni
      have hni_lo : -M₀ ≤ n i := by
        have := neg_abs_le (n i)
        omega
      rw [abs_lt]
      constructor
      · have h1 : -(M * ℓ) = -(M : ℤ) * ℓ := by ring
        have h2 : (-(M : ℤ) : ℝ) < n i := by
          simp only [M]
          have : -(M₀ + 2 : ℤ) < n i := by omega
          exact_mod_cast this
        calc -(M * ℓ) = -(M : ℤ) * ℓ := h1
          _ < (n i : ℝ) * ℓ := by nlinarith
          _ ≤ x i := hxi.1
      · have h1 : (n i : ℝ) + 1 ≤ (M₀ : ℝ) + 1 := by
          have : (n i : ℝ) ≤ M₀ := by exact_mod_cast hni_hi
          linarith
        have h2 : ((M₀ : ℤ) + 1 : ℝ) < M := by
          simp only [M]
          have : (M₀ + 1 : ℤ) < M₀ + 2 := by omega
          exact_mod_cast this
        calc x i < ((n i : ℤ) + 1) * ℓ := hxi.2
          _ = ((n i : ℝ) + 1) * ℓ := by push_cast; ring
          _ ≤ ((M₀ : ℝ) + 1) * ℓ := by nlinarith
          _ < (M : ℝ) * ℓ := by nlinarith
    calc √(∑ i, ‖x i‖ ^ 2)
        ≤ √(∑ _i : Fin d, (M * ℓ) ^ 2) := by
          apply Real.sqrt_le_sqrt
          apply Finset.sum_le_sum
          intro i _
          rw [Real.norm_eq_abs]
          have hbi := hbound i
          have h1 : (x i) ^ 2 ≤ (|x i|) ^ 2 := by rw [sq_abs]
          have hMℓ_pos : (0 : ℝ) < M * ℓ := by
            apply mul_pos _ hℓ
            exact_mod_cast hM_pos
          have h2 : |x i| ^ 2 ≤ (M * ℓ) ^ 2 := by
            apply sq_le_sq' _ (le_of_lt hbi)
            linarith [abs_nonneg (x i)]
          linarith
      _ = √(d * (M * ℓ) ^ 2) := by simp [Finset.sum_const]
      _ = √d * |((M : ℤ) : ℝ) * ℓ| := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq_eq_abs]
      _ = √d * (M * ℓ) := by
          congr 1
          rw [abs_of_pos]
          apply mul_pos
          · exact_mod_cast hM_pos
          · exact hℓ
      _ < √d * M * ℓ + 1 := by linarith

/-- Hypercubes have diameter √d · ℓ. -/
lemma hypercube_diam {ℓ : ℝ} (hℓ : 0 < ℓ) (n : Fin d → ℤ) :
    Metric.diam (hypercube ℓ n) = Real.sqrt d * ℓ := by
  -- The diameter is the max distance between two points in the hypercube
  -- The furthest points are opposite corners, at distance √(d * ℓ²) = √d * ℓ
  apply le_antisymm
  · -- Upper bound: diam ≤ √d * ℓ
    apply Metric.diam_le_of_forall_dist_le
    · positivity
    · intro x hx y hy
      simp only [hypercube, Set.mem_setOf_eq] at hx hy
      -- dist x y = √(∑ (x i - y i)²)
      -- Each |x i - y i| ≤ ℓ since both are in [n i * ℓ, (n i + 1) * ℓ)
      rw [EuclideanSpace.dist_eq]
      calc √(∑ i, ‖x i - y i‖ ^ 2)
          ≤ √(∑ _i : Fin d, ℓ ^ 2) := by
            apply Real.sqrt_le_sqrt
            apply Finset.sum_le_sum
            intro i _
            rw [Real.norm_eq_abs, sq_abs]
            apply sq_le_sq'
            · linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
            · have hbound : x i - y i ≤ ℓ := by linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
              linarith
        _ = √(d * ℓ ^ 2) := by simp [Finset.sum_const]
        _ = √d * ℓ := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hℓ.le]
  · -- Lower bound: diam ≥ √d * ℓ
    -- Construct two opposite corners of the hypercube
    -- Corner 1: (n i * ℓ) in each coordinate (left corner)
    -- Corner 2: ((n i + 1) * ℓ - ε) in each coordinate (approaching right corner)
    -- The distance approaches √d * ℓ as ε → 0
    by_cases hd : d = 0
    · -- If d = 0, the hypercube is a singleton and diam = 0 = √0 * ℓ
      subst hd
      simp [Metric.diam, Real.sqrt_zero]
    · -- d > 0
      -- Use le_of_forall_lt: to show √d * ℓ ≤ diam, show ∀ t < √d * ℓ, t ≤ diam
      apply le_of_forall_lt
      intro t ht
      -- If t ≤ 0, then t < diam(hypercube) since diam > 0 for d > 0
      by_cases ht_pos : t ≤ 0
      · -- diam > 0 for d > 0 because we can exhibit two distinct points
        have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
        have hdiam_pos : 0 < Metric.diam (hypercube ℓ n) := by
          -- Use points: p = left corner, q = shifted by ℓ/2 in first coord
          obtain ⟨i₀⟩ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
          let p : EuclideanSpace ℝ (Fin d) :=
            (WithLp.equiv 2 _).symm (fun j => (n j : ℝ) * ℓ)
          let q : EuclideanSpace ℝ (Fin d) :=
            (WithLp.equiv 2 _).symm (fun j => (n j : ℝ) * ℓ + if j = i₀ then ℓ / 2 else 0)
          have hp : p ∈ hypercube ℓ n := by
            intro j
            simp only [p]
            change (n j : ℝ) * ℓ ≤ (n j : ℝ) * ℓ ∧ (n j : ℝ) * ℓ < ((n j : ℝ) + 1) * ℓ
            exact ⟨le_refl _, by linarith⟩
          have hq : q ∈ hypercube ℓ n := by
            intro j
            simp only [q]
            constructor
            · by_cases hji : j = i₀
              · simp [hji]; linarith
              · simp [hji]
            · by_cases hji : j = i₀
              · simp [hji]; linarith
              · simp [hji]; linarith
          -- dist(p, q) = ℓ/2 > 0
          have hdist_pos : 0 < dist p q := by
            rw [EuclideanSpace.dist_eq]
            apply Real.sqrt_pos.mpr
            apply Finset.sum_pos'
            · intro j _; exact sq_nonneg _
            · use i₀, Finset.mem_univ i₀
              have hp_i₀ : p i₀ = (n i₀ : ℝ) * ℓ := rfl
              have hq_i₀ : q i₀ = (n i₀ : ℝ) * ℓ + ℓ / 2 := by simp [q]
              simp only [Real.dist_eq, hp_i₀, hq_i₀]
              rw [show ((n i₀ : ℝ) * ℓ) - ((n i₀ : ℝ) * ℓ + ℓ / 2) = -(ℓ / 2) by ring]
              rw [abs_neg, abs_of_pos (by linarith : ℓ / 2 > 0)]
              positivity
          calc 0 < dist p q := hdist_pos
            _ ≤ Metric.diam (hypercube ℓ n) :=
              Metric.dist_le_diam_of_mem (hypercube_isBounded hℓ n) hp hq
        linarith
      push_neg at ht_pos
      -- Now t > 0 and t < √d * ℓ
      -- We need to find two points in the hypercube with dist > t
      -- The left corner p and a point q near the right corner work
      let p : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 _).symm (fun i => (n i : ℝ) * ℓ)
      -- Choose ε small enough that √d * (ℓ - ε) > t
      have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      have hsqrt_d_pos : 0 < √d := Real.sqrt_pos.mpr hd_pos
      -- We need √d * (ℓ - ε) > t, i.e., ℓ - ε > t / √d, i.e., ε < ℓ - t / √d
      have h_gap : t / √d < ℓ := by
        rw [div_lt_iff₀ hsqrt_d_pos]
        calc t < √d * ℓ := ht
          _ = ℓ * √d := by ring
      set ε := (ℓ - t / √d) / 2 with hε_def
      have hε_pos : 0 < ε := by
        simp only [hε_def]
        linarith
      have hε_lt_ℓ : ε < ℓ := by
        simp only [hε_def]
        -- (ℓ - t/√d)/2 < ℓ ⟺ ℓ - t/√d < 2ℓ ⟺ -t/√d < ℓ ⟺ t/√d > -ℓ
        -- Since t > 0 (from ht_pos) and √d > 0, we have t/√d > 0 > -ℓ
        have h_lower : t / √d > -ℓ := by
          calc t / √d > 0 / √d := by { apply div_lt_div_of_pos_right ht_pos hsqrt_d_pos }
            _ = 0 := by simp
            _ > -ℓ := by linarith
        linarith
      let q : EuclideanSpace ℝ (Fin d) :=
        (WithLp.equiv 2 _).symm (fun i => ((n i : ℝ) + 1) * ℓ - ε)
      -- Show p ∈ hypercube
      have hp : p ∈ hypercube ℓ n := by
        intro i
        simp only [p]
        change (n i : ℝ) * ℓ ≤ (n i : ℝ) * ℓ ∧ (n i : ℝ) * ℓ < ((n i : ℝ) + 1) * ℓ
        constructor
        · exact le_refl _
        · linarith
      -- Show q ∈ hypercube
      have hq : q ∈ hypercube ℓ n := by
        intro i
        simp only [q]
        change (n i : ℝ) * ℓ ≤ ((n i : ℝ) + 1) * ℓ - ε ∧
               ((n i : ℝ) + 1) * ℓ - ε < ((n i : ℝ) + 1) * ℓ
        constructor
        · linarith
        · linarith
      -- Compute dist p q
      have hdist : dist p q = √d * (ℓ - ε) := by
        rw [EuclideanSpace.dist_eq]
        have h_sum : ∑ i : Fin d, dist (p i) (q i) ^ 2 = d * (ℓ - ε) ^ 2 := by
          have h_term : ∀ i : Fin d, dist (p i) (q i) ^ 2 = (ℓ - ε) ^ 2 := by
            intro i
            -- p i = (n i : ℝ) * ℓ, q i = ((n i : ℝ) + 1) * ℓ - ε
            have hp_i : p i = (n i : ℝ) * ℓ := rfl
            have hq_i : q i = ((n i : ℝ) + 1) * ℓ - ε := rfl
            simp only [hp_i, hq_i, Real.dist_eq]
            have h1 : (n i : ℝ) * ℓ - (((n i : ℝ) + 1) * ℓ - ε) = ε - ℓ := by ring
            rw [h1, abs_of_neg (by linarith : ε - ℓ < 0), neg_sub]
          simp_rw [h_term]
          simp [Finset.sum_const]
        rw [h_sum, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by linarith : 0 ≤ ℓ - ε)]
      -- Show t < dist p q ≤ diam
      have hdist_lb : t < dist p q := by
        rw [hdist]
        have hε_bound : ε < ℓ - t / √d := by
          simp only [hε_def]
          linarith
        have h1 : ℓ - ε > t / √d := by linarith
        calc t = √d * (t / √d) := by field_simp
          _ < √d * (ℓ - ε) := by nlinarith
      calc t < dist p q := hdist_lb
        _ ≤ Metric.diam (hypercube ℓ n) :=
            Metric.dist_le_diam_of_mem (hypercube_isBounded hℓ n) hp hq

/-- A hypercube that intersects B(0, R) is contained in B(0, R + √d·ℓ). -/
lemma hypercube_inter_ball_subset {ℓ R : ℝ} (hℓ : 0 < ℓ) (n : Fin d → ℤ)
    (h : (hypercube ℓ n ∩ ball 0 R).Nonempty) :
    hypercube ℓ n ⊆ ball 0 (R + Real.sqrt d * ℓ) := by
  -- If x ∈ hypercube ∩ B(0,R) and y ∈ hypercube, then
  -- ‖y‖ ≤ ‖x‖ + ‖y - x‖ < R + diam(hypercube) = R + √d * ℓ
  obtain ⟨x, hxC, hxB⟩ := h
  intro y hy
  simp only [Metric.mem_ball] at hxB ⊢
  -- Use triangle inequality: dist(y, 0) ≤ dist(y, x) + dist(x, 0)
  have hdiam : dist y x ≤ Metric.diam (hypercube ℓ n) :=
    Metric.dist_le_diam_of_mem (hypercube_isBounded hℓ n) hy hxC
  have hdiamVal : Metric.diam (hypercube ℓ n) = Real.sqrt d * ℓ := hypercube_diam hℓ n
  calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
    _ ≤ Metric.diam (hypercube ℓ n) + dist x 0 := by linarith
    _ = Real.sqrt d * ℓ + dist x 0 := by rw [hdiamVal]
    _ < Real.sqrt d * ℓ + R := by linarith
    _ = R + Real.sqrt d * ℓ := by ring

/-- A hypercube not contained in B(0, R) doesn't intersect B(0, R - √d·ℓ). -/
lemma hypercube_not_subset_ball {ℓ R : ℝ} (hℓ : 0 < ℓ) (n : Fin d → ℤ)
    (h : ¬ hypercube ℓ n ⊆ ball 0 R) :
    hypercube ℓ n ∩ ball 0 (R - Real.sqrt d * ℓ) = ∅ := by
  -- If y ∈ hypercube but y ∉ B(0, R), and x ∈ hypercube ∩ B(0, R - √d·ℓ),
  -- then R ≤ ‖y‖ ≤ ‖x‖ + diam ≤ (R - √d·ℓ) + √d·ℓ = R, contradiction
  by_contra hne
  simp only [Set.not_subset, Metric.mem_ball, not_lt] at h
  obtain ⟨y, hyC, hyB⟩ := h
  have hne' : (hypercube ℓ n ∩ ball 0 (R - Real.sqrt d * ℓ)).Nonempty := by
    rwa [Set.nonempty_iff_ne_empty]
  obtain ⟨x, hxC, hxB⟩ := hne'
  simp only [Metric.mem_ball] at hxB
  have hdiam : dist y x ≤ Metric.diam (hypercube ℓ n) :=
    Metric.dist_le_diam_of_mem (hypercube_isBounded hℓ n) hyC hxC
  have htri : dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
  rw [hypercube_diam hℓ] at hdiam
  linarith [dist_nonneg (x := x) (y := 0)]

/-! ### Density in Hypercubes -/

/-- The set of hypercube indices such that the hypercube is contained in B(0, R). -/
def hypercubesInBall (ℓ R : ℝ) : Set (Fin d → ℤ) :=
  {n | hypercube ℓ n ⊆ ball 0 R}

/-- The union of hypercubes contained in B(0, R + √d·ℓ) covers B(0, R). -/
lemma ball_subset_union_hypercubes {ℓ R : ℝ} (hℓ : 0 < ℓ) :
    ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆
      ⋃ n ∈ hypercubesInBall ℓ (R + Real.sqrt d * ℓ), hypercube ℓ n := by
  intro x hx
  -- Every point x lies in some hypercube n
  obtain ⟨n, hn, _⟩ := mem_hypercube_unique hℓ x
  -- Show this hypercube is in hypercubesInBall
  simp only [Set.mem_iUnion, hypercubesInBall, Set.mem_setOf_eq]
  use n
  refine ⟨?_, hn⟩
  -- Need: hypercube ℓ n ⊆ ball 0 (R + √d·ℓ)
  exact hypercube_inter_ball_subset hℓ n ⟨x, hn, hx⟩

/-- Define the "local density" of a packing in a set S as volume(balls ∩ S) / volume(S). -/
noncomputable def SpherePacking.localDensity (S : SpherePacking d)
    (A : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  volume (S.balls ∩ A) / volume A

/-- If the average density over a union is at least Δ > 0, then some component has density at least Δ.
This is a pigeonhole-type argument. -/
lemma exists_hypercube_high_density (S : SpherePacking d) {ℓ R : ℝ} {Δ : ℝ≥0∞}
    (hΔ : S.localDensity (⋃ n ∈ hypercubesInBall (d := d) ℓ R, hypercube ℓ n) ≥ Δ)
    (hΔpos : 0 < Δ)
    (hcubes : (hypercubesInBall (d := d) ℓ R).Finite)
    (hℓ : 0 < ℓ) :
    ∃ n ∈ hypercubesInBall (d := d) ℓ R, S.localDensity (hypercube ℓ n) ≥ Δ := by
  -- Pigeonhole argument: If the average density ≥ Δ over a union of disjoint sets,
  -- then some component must have density ≥ Δ.
  by_contra h
  push_neg at h
  -- h : ∀ n ∈ hypercubesInBall, localDensity (hypercube n) < Δ
  simp only [SpherePacking.localDensity] at hΔ h
  -- Handle the empty case first
  by_cases hempty : (hypercubesInBall (d := d) ℓ R).Nonempty
  · -- Nonempty case: use pigeonhole
    -- The key insight is that if all individual densities < Δ, then the average < Δ
    -- This contradicts hΔ
    apply not_le.mpr _ hΔ
    -- Rewrite intersection with union using Set.inter_iUnion₂
    rw [Set.inter_iUnion₂]
    -- The hypercubes are pairwise disjoint
    have hDisjoint : (hcubes.toFinset : Set (Fin d → ℤ)).PairwiseDisjoint (hypercube ℓ) := by
      intro n _ m _ hnm
      exact hypercubes_pairwise_disjoint hℓ hnm
    -- Each hypercube is measurable (it's a product of half-open intervals)
    have hHypercubeMeas : ∀ n : Fin d → ℤ, MeasurableSet (hypercube ℓ n) := fun n => by
      unfold hypercube
      have : {x : EuclideanSpace ℝ (Fin d) | ∀ i, (n i : ℝ) * ℓ ≤ x i ∧ x i < ((n i : ℝ) + 1) * ℓ} =
             ⋂ i : Fin d, {x | (n i : ℝ) * ℓ ≤ x i ∧ x i < ((n i : ℝ) + 1) * ℓ} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
      rw [this]
      apply MeasurableSet.iInter
      intro i
      -- The coordinate function is measurable
      have hMeasCoord : Measurable (fun x : EuclideanSpace ℝ (Fin d) => x i) := by
        exact (EuclideanSpace.proj i).continuous.measurable
      exact measurableSet_Ico.preimage hMeasCoord
    -- The pairwise disjointness of balls ∩ hypercube follows from disjointness of hypercubes
    have hBallsDisjoint : (hcubes.toFinset : Set (Fin d → ℤ)).PairwiseDisjoint
        (fun n => S.balls ∩ hypercube ℓ n) := by
      intro n hn m hm hnm
      exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right (hDisjoint hn hm hnm)
    -- Convert the biUnion over the set to biUnion over the finset
    have hFinsetEq : ⋃ n ∈ hypercubesInBall (d := d) ℓ R, hypercube ℓ n =
                     ⋃ n ∈ hcubes.toFinset, hypercube ℓ n := by
      ext x
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
    have hBallsFinsetEq : ⋃ n ∈ hypercubesInBall (d := d) ℓ R, S.balls ∩ hypercube ℓ n =
                          ⋃ n ∈ hcubes.toFinset, S.balls ∩ hypercube ℓ n := by
      ext x
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
    rw [hBallsFinsetEq, hFinsetEq]
    -- Use measure_biUnion_finset for disjoint measurable sets
    -- S.balls is measurable (it's an open set, being a union of open balls)
    have hBallsMeas : MeasurableSet S.balls := isOpen_iUnion (fun _ => isOpen_ball) |>.measurableSet
    rw [measure_biUnion_finset (fun n hn m hm hnm => hBallsDisjoint hn hm hnm)
        (fun n _ => hBallsMeas.inter (hHypercubeMeas n)),
        measure_biUnion_finset (fun n hn m hm hnm => hDisjoint hn hm hnm)
        (fun n _ => hHypercubeMeas n)]
    -- Now we need to show: (Σ vol(balls ∩ Cᵢ)) / (Σ vol(Cᵢ)) < Δ
    -- Given: ∀ i, vol(balls ∩ Cᵢ) / vol(Cᵢ) < Δ
    -- First establish that hypercubes have positive finite volume
    have hVolPos : ∀ n : Fin d → ℤ, 0 < volume (hypercube ℓ n) := by
      intro n
      -- The hypercube has nonempty interior (it's a product of open intervals in each coordinate)
      have hInteriorNonempty : (interior (hypercube ℓ n)).Nonempty := by
        -- The "center" of the hypercube is in the interior
        let center := (WithLp.equiv 2 _).symm (fun i => ((n i : ℝ) + 1/2) * ℓ)
        refine ⟨center, ?_⟩
        rw [mem_interior]
        -- Use the open ball around the center with radius ℓ/4
        refine ⟨ball center (ℓ / 4), ?_, isOpen_ball, Metric.mem_ball_self (by linarith)⟩
        intro y hy
        simp only [hypercube, Set.mem_setOf_eq, mem_ball] at hy ⊢
        intro i
        -- The center coordinate is ((n i) + 1/2) * ℓ
        have hcenter : center i = ((n i : ℝ) + 1/2) * ℓ := by
          simp only [center, WithLp.equiv_symm_apply]
        -- Distance bound gives coordinate bound via Cauchy-Schwarz
        -- |y i - center i| ≤ ‖y - center‖ = dist y center
        have hcoord : |y i - center i| ≤ dist y center := by
          have hsum : 0 ≤ ∑ j : Fin d, ‖y j - center j‖ ^ 2 :=
            Finset.sum_nonneg fun j _ => sq_nonneg _
          have hterm : ‖y i - center i‖ ^ 2 ≤ ∑ j : Fin d, ‖y j - center j‖ ^ 2 := by
            apply Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          rw [Real.norm_eq_abs] at hterm
          calc |y i - center i| = √(|y i - center i| ^ 2) := by rw [Real.sqrt_sq (abs_nonneg _)]
            _ ≤ √(∑ j, |y j - center j| ^ 2) := Real.sqrt_le_sqrt hterm
            _ = √(∑ j, ‖y j - center j‖ ^ 2) := by simp only [Real.norm_eq_abs]
            _ = dist y center := (EuclideanSpace.dist_eq y center).symm
        have hbound : |y i - center i| < ℓ / 4 := lt_of_le_of_lt hcoord hy
        rw [hcenter, abs_lt] at hbound
        constructor <;> linarith [hbound.1, hbound.2]
      exact MeasureTheory.Measure.measure_pos_of_nonempty_interior _ hInteriorNonempty
    have hVolFinite : ∀ n : Fin d → ℤ, volume (hypercube ℓ n) ≠ ⊤ := fun n =>
      (hypercube_isBounded hℓ n).measure_lt_top.ne
    -- Since the finset is nonempty, sums are well-behaved
    have hNonempty : hcubes.toFinset.Nonempty := by
      rwa [Set.Finite.toFinset_nonempty]
    -- Use the bound on each component
    have hBound : ∀ n ∈ hcubes.toFinset, volume (S.balls ∩ hypercube ℓ n) <
        Δ * volume (hypercube ℓ n) := by
      intro n hn
      have hn' := hcubes.mem_toFinset.mp hn
      specialize h n hn'
      have hVolnPos := hVolPos n
      have hVolnFinite := hVolFinite n
      exact (ENNReal.div_lt_iff (Or.inl hVolnPos.ne') (Or.inl hVolnFinite)).mp h
    -- Sum the bounds using ENNReal.sum_lt_sum_of_nonempty
    have hSumBound : ∑ n ∈ hcubes.toFinset, volume (S.balls ∩ hypercube ℓ n) <
                     Δ * ∑ n ∈ hcubes.toFinset, volume (hypercube ℓ n) := by
      rw [Finset.mul_sum]
      exact ENNReal.sum_lt_sum_of_nonempty hNonempty hBound
    -- The sum of volumes is positive and finite
    have hVolSum_pos : 0 < ∑ n ∈ hcubes.toFinset, volume (hypercube ℓ n) := by
      obtain ⟨n₀, hn₀⟩ := hNonempty
      calc 0 < volume (hypercube ℓ n₀) := hVolPos n₀
        _ ≤ ∑ n ∈ hcubes.toFinset, volume (hypercube ℓ n) :=
            Finset.single_le_sum (f := fun n => volume (hypercube ℓ n))
              (fun _ _ => zero_le _) hn₀
    have hVolSum_ne_top : ∑ n ∈ hcubes.toFinset, volume (hypercube ℓ n) ≠ ⊤ := by
      rw [ENNReal.sum_ne_top]
      intro n _
      exact hVolFinite n
    exact (ENNReal.div_lt_iff (Or.inl hVolSum_pos.ne') (Or.inl hVolSum_ne_top)).mpr hSumBound
  · -- Empty case: contradiction from hΔpos and hΔ
    push_neg at hempty
    simp only [hempty, Set.biUnion_empty, Set.inter_empty, measure_empty, ENNReal.zero_div] at hΔ
    -- hΔ : 0 ≥ Δ with hΔpos : 0 < Δ, contradiction
    exact (not_lt.mpr hΔ) hΔpos

/-! ### Density Transfer Lemmas -/

/-- In EuclideanSpace, each coordinate difference is bounded by the distance. -/
lemma EuclideanSpace.abs_sub_le_dist (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i - y i| ≤ dist x y := by
  have hsum : 0 ≤ ∑ j : Fin d, ‖x j - y j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hterm : ‖x i - y i‖ ^ 2 ≤ ∑ j : Fin d, ‖x j - y j‖ ^ 2 := by
    apply Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs] at hterm
  calc |x i - y i| = √(|x i - y i| ^ 2) := by rw [Real.sqrt_sq (abs_nonneg _)]
    _ ≤ √(∑ j, |x j - y j| ^ 2) := Real.sqrt_le_sqrt hterm
    _ = √(∑ j, ‖x j - y j‖ ^ 2) := by simp only [Real.norm_eq_abs]
    _ = dist x y := (EuclideanSpace.dist_eq x y).symm

/-- The inner hypercube C' with the same center as C but side length (ℓ - 4r). -/
def innerHypercube (ℓ r : ℝ) (n : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, (n i : ℝ) * ℓ + 2 * r ≤ x i ∧ x i < ((n i : ℝ) + 1) * ℓ - 2 * r}

/-- A ball of radius r centered at a point in the inner hypercube is contained in the hypercube. -/
lemma ball_subset_hypercube_of_center_in_inner {ℓ r : ℝ} (_hℓ : 4 * r < ℓ) (hr : 0 < r)
    (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ innerHypercube ℓ r n) :
    ball x r ⊆ hypercube ℓ n := by
  -- If x ∈ innerHypercube, then for each coordinate i:
  --   n i * ℓ + 2r ≤ x i < (n i + 1) * ℓ - 2r
  -- For any y with ‖y - x‖ < r, we have |y i - x i| < r, so:
  --   n i * ℓ + r < y i < (n i + 1) * ℓ - r
  -- which implies n i * ℓ ≤ y i < (n i + 1) * ℓ
  intro y hy
  simp only [hypercube, innerHypercube, Set.mem_setOf_eq] at hx ⊢
  simp only [Metric.mem_ball] at hy
  intro i
  have hxi := hx i
  -- |y i - x i| ≤ ‖y - x‖ < r
  -- In EuclideanSpace, each coordinate difference is bounded by the norm
  have hcoord : |y i - x i| < r := by
    have hdist : |y i - x i| ≤ dist y x := EuclideanSpace.abs_sub_le_dist y x i
    linarith
  constructor
  · -- n i * ℓ ≤ y i
    have h1 : x i - r < y i := by linarith [abs_sub_lt_iff.mp hcoord]
    linarith [hxi.1]
  · -- y i < (n i + 1) * ℓ
    have h2 : y i < x i + r := by linarith [abs_sub_lt_iff.mp hcoord]
    linarith [hxi.2]

/-- If a ball of radius r is not contained in the hypercube, the ball doesn't intersect
the inner hypercube. This is the key lemma: balls that "stick out" of C don't touch C'. -/
lemma ball_disjoint_inner_of_not_subset {ℓ r : ℝ} (_hℓ : 4 * r < ℓ)
    (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) (hx : ¬(ball x r ⊆ hypercube ℓ n)) :
    ball x r ∩ innerHypercube ℓ r n = ∅ := by
  -- Since ball x r ⊈ hypercube, there exists z ∈ ball x r with z ∉ hypercube
  -- This means for some i, either z i < n i * ℓ or z i ≥ (n i + 1) * ℓ
  -- Since |z i - x i| < r, this gives x i < n i * ℓ + r or x i ≥ (n i + 1) * ℓ - r
  -- Now any y ∈ ball x r ∩ innerHypercube would satisfy:
  --   |y i - x i| < r and n i * ℓ + 2r ≤ y i < (n i + 1) * ℓ - 2r
  -- Case 1: x i < n i * ℓ + r → y i < x i + r < n i * ℓ + 2r, contradicting y i ≥ n i * ℓ + 2r
  -- Case 2: x i ≥ (n i + 1) * ℓ - r → y i > x i - r ≥ (n i + 1) * ℓ - 2r, contradiction
  rw [Set.not_subset] at hx
  obtain ⟨z, hz_ball, hz_not⟩ := hx
  simp only [hypercube, Set.mem_setOf_eq, not_forall] at hz_not
  obtain ⟨i, hi_not⟩ := hz_not
  -- hi_not : ¬(n i * ℓ ≤ z i ∧ z i < (n i + 1) * ℓ)
  -- This means: z i < n i * ℓ ∨ (n i + 1) * ℓ ≤ z i
  simp only [not_and, not_lt] at hi_not
  have hz_coord : |z i - x i| < r := by
    have hdist : |z i - x i| ≤ dist z x := EuclideanSpace.abs_sub_le_dist z x i
    simp only [Metric.mem_ball] at hz_ball
    linarith
  ext y
  simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_empty_iff_false, iff_false, not_and]
  intro hy
  simp only [innerHypercube, Set.mem_setOf_eq]
  intro hyi_all
  have hyi := hyi_all i
  have hy_coord : |y i - x i| < r := by
    have hdist : |y i - x i| ≤ dist y x := EuclideanSpace.abs_sub_le_dist y x i
    linarith
  -- hi_not says: if z i ≥ n i * ℓ, then z i ≥ (n i + 1) * ℓ
  -- Contrapositive: if z i < (n i + 1) * ℓ, then z i < n i * ℓ
  by_cases hzlo : z i < (n i : ℝ) * ℓ
  · -- z i < n i * ℓ, so x i < n i * ℓ + r (from |z i - x i| < r)
    have hx_lo : x i < (n i : ℝ) * ℓ + r := by
      have := abs_sub_lt_iff.mp hz_coord
      linarith
    -- y i ≥ n i * ℓ + 2r but y i < x i + r < n i * ℓ + 2r, contradiction
    have hy_hi : y i < x i + r := by linarith [abs_sub_lt_iff.mp hy_coord]
    linarith [hyi.1]
  · -- z i ≥ n i * ℓ, so by hi_not: z i ≥ (n i + 1) * ℓ
    push_neg at hzlo
    have hzhi := hi_not hzlo
    -- x i ≥ (n i + 1) * ℓ - r (from |z i - x i| < r)
    have hx_hi : x i ≥ ((n i : ℝ) + 1) * ℓ - r := by
      have := abs_sub_lt_iff.mp hz_coord
      linarith
    -- y i < (n i + 1) * ℓ - 2r but y i > x i - r ≥ (n i + 1) * ℓ - 2r, contradiction
    have hy_lo : x i - r < y i := by linarith [abs_sub_lt_iff.mp hy_coord]
    linarith [hyi.2]

/-- The volume of C \ C' is at most (1 - ((ℓ-4r)/ℓ)^d) times the volume of C. -/
lemma volume_hypercube_diff_inner {ℓ r : ℝ} (hℓ : 4 * r < ℓ) (hr : 0 < r) (_hd : 0 < d)
    (n : Fin d → ℤ) :
    volume (hypercube ℓ n \ innerHypercube ℓ r n) =
      volume (hypercube ℓ n) - volume (innerHypercube ℓ r n) := by
  -- innerHypercube ⊆ hypercube, and both are measurable
  -- So volume(C \ C') = volume(C) - volume(C')
  have hℓpos : 0 < ℓ := by linarith
  apply MeasureTheory.measure_diff
  · -- innerHypercube ⊆ hypercube
    intro x hx
    simp only [innerHypercube, hypercube, Set.mem_setOf_eq] at hx ⊢
    intro i
    have hxi := hx i
    constructor
    · linarith [hxi.1]
    · linarith [hxi.2]
  · -- innerHypercube is measurable
    -- The innerHypercube is a product of Ico intervals which is measurable
    apply MeasurableSet.nullMeasurableSet
    -- The innerHypercube is the intersection of finitely many preimages of Ico intervals
    -- under the projection functions x ↦ x i, which are measurable
    have h : innerHypercube ℓ r n = ⋂ i : Fin d,
        (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹'
          Set.Ico ((n i : ℝ) * ℓ + 2*r) (((n i : ℝ) + 1) * ℓ - 2*r) := by
      ext x
      simp only [innerHypercube, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ico]
    rw [h]
    apply MeasurableSet.iInter
    intro i
    -- Use MeasurableEquiv.toLp (the non-deprecated version)
    -- (fun x : EuclideanSpace ℝ (Fin d) => x i) = (fun y => y i) ∘ toLp⁻¹
    have heq : (fun x : EuclideanSpace ℝ (Fin d) => x i) =
        (fun y : Fin d → ℝ => y i) ∘ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm := rfl
    rw [heq, Set.preimage_comp]
    apply (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    exact measurable_pi_apply i measurableSet_Ico
  · -- volume(innerHypercube) ≠ ⊤
    -- innerHypercube is bounded (contained in hypercube which is bounded)
    -- Bounded measurable sets have finite volume in finite dimensions
    have hbdd : Bornology.IsBounded (innerHypercube ℓ r n) := by
      apply Bornology.IsBounded.subset (hypercube_isBounded hℓpos n)
      intro x hx
      simp only [innerHypercube, hypercube, Set.mem_setOf_eq] at hx ⊢
      intro i
      have hxi := hx i
      constructor <;> linarith [hxi.1, hxi.2]
    -- In ℝ^d, bounded sets have finite volume
    exact hbdd.measure_lt_top.ne

/-- The inner hypercube is nonempty when ℓ > 4r and r ≥ 0. -/
lemma innerHypercube_nonempty {ℓ r : ℝ} (hℓ : 4 * r < ℓ) (hr : 0 ≤ r) (n : Fin d → ℤ) :
    (innerHypercube ℓ r n).Nonempty := by
  -- The center of the hypercube is in the inner hypercube when ℓ > 4r
  -- Center is at ((n i) + 1/2) * ℓ for each coordinate i
  let center : EuclideanSpace ℝ (Fin d) :=
    (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => ((n i : ℝ) + 1/2) * ℓ)
  use center
  simp only [innerHypercube, Set.mem_setOf_eq]
  intro i
  have hℓpos : 0 < ℓ := by linarith
  -- center i = ((n i) + 1/2) * ℓ
  have hcenter : center i = ((n i : ℝ) + 1/2) * ℓ := rfl
  rw [hcenter]
  constructor
  · -- ((n i) + 1/2) * ℓ ≥ n i * ℓ + 2r
    -- i.e., ℓ/2 ≥ 2r, i.e., ℓ ≥ 4r (which follows from hℓ)
    calc (n i : ℝ) * ℓ + 2 * r
        ≤ (n i : ℝ) * ℓ + ℓ / 2 := by linarith
      _ = ((n i : ℝ) + 1/2) * ℓ := by ring
  · -- ((n i) + 1/2) * ℓ < (n i + 1) * ℓ - 2r
    -- i.e., ℓ/2 + 2r < ℓ, i.e., 4r < ℓ (which is hℓ)
    calc ((n i : ℝ) + 1/2) * ℓ = (n i : ℝ) * ℓ + ℓ / 2 := by ring
      _ < (n i : ℝ) * ℓ + ℓ - 2 * r := by linarith
      _ = ((n i : ℝ) + 1) * ℓ - 2 * r := by ring

/-- The inner hypercube has positive volume when ℓ > 4r. -/
lemma innerHypercube_volume_pos {ℓ r : ℝ} (hℓ : 4 * r < ℓ) (hr : 0 < r) (hd : 0 < d)
    (n : Fin d → ℤ) : 0 < volume (innerHypercube ℓ r n) := by
  -- The inner hypercube contains a ball around its center, hence has positive measure
  have hℓpos : 0 < ℓ := by linarith
  -- The center ((n i) + 1/2) * ℓ is in the interior
  let center : EuclideanSpace ℝ (Fin d) :=
    (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => ((n i : ℝ) + 1/2) * ℓ)
  have hInteriorNonempty : (interior (innerHypercube ℓ r n)).Nonempty := by
    use center
    rw [mem_interior]
    -- Use a small ball around the center with radius less than the margin
    have hmargin : 0 < (ℓ - 4 * r) / 4 := by linarith
    refine ⟨ball center ((ℓ - 4 * r) / 4), ?_, isOpen_ball, Metric.mem_ball_self hmargin⟩
    -- Points in this ball are in innerHypercube
    intro y hy
    simp only [innerHypercube, Set.mem_setOf_eq] at hy ⊢
    intro i
    -- center i = ((n i) + 1/2) * ℓ
    have hcenter : center i = ((n i : ℝ) + 1/2) * ℓ := rfl
    -- By Cauchy-Schwarz, |y i - center i| ≤ dist y center < margin
    have hcoord : |y i - center i| < (ℓ - 4 * r) / 4 := by
      calc |y i - center i| ≤ dist y center := EuclideanSpace.abs_sub_le_dist y center i
        _ < (ℓ - 4 * r) / 4 := mem_ball.mp hy
    rw [hcenter, abs_lt] at hcoord
    constructor
    · nlinarith [hcoord.1]
    · nlinarith [hcoord.2]
  exact MeasureTheory.Measure.measure_pos_of_nonempty_interior _ hInteriorNonempty

/-- The inner hypercube has finite volume. -/
lemma innerHypercube_volume_ne_top {ℓ r : ℝ} (hℓ : 4 * r < ℓ) (hr : 0 ≤ r) (n : Fin d → ℤ) :
    volume (innerHypercube ℓ r n) ≠ ⊤ := by
  -- The inner hypercube is bounded (subset of the hypercube), hence has finite measure
  have hℓpos : 0 < ℓ := by nlinarith
  have hbdd : Bornology.IsBounded (innerHypercube ℓ r n) := by
    apply Bornology.IsBounded.subset (hypercube_isBounded hℓpos n)
    intro x hx
    simp only [innerHypercube, hypercube, Set.mem_setOf_eq] at hx ⊢
    intro i
    have hxi := hx i
    constructor
    · nlinarith [hxi.1]
    · nlinarith [hxi.2]
  exact hbdd.measure_lt_top.ne

/-! ### Constructing the Periodic Packing -/

/-- The centers of balls in S that are completely contained in a hypercube C. -/
def SpherePacking.centersInHypercube (S : SpherePacking d) (ℓ : ℝ) (n : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ S.centers | ball x (S.separation / 2) ⊆ hypercube ℓ n}

/-- Balls with centers in the inner hypercube are completely contained in the hypercube. -/
lemma SpherePacking.centersInHypercube_subset_inner {ℓ : ℝ} (S : SpherePacking d)
    (hℓ : 4 * (S.separation / 2) < ℓ) (n : Fin d → ℤ) :
    S.centers ∩ innerHypercube ℓ (S.separation / 2) n ⊆ S.centersInHypercube ℓ n := by
  intro x ⟨hxS, hxI⟩
  simp only [centersInHypercube, Set.mem_setOf_eq]
  constructor
  · exact hxS
  · -- Ball centered at x with radius S.separation/2 is contained in hypercube
    exact ball_subset_hypercube_of_center_in_inner hℓ (half_pos S.separation_pos) n x hxI

/-- Translate a point by a lattice vector (m - n) * ℓ in each coordinate. -/
def translateByLattice (ℓ : ℝ) (n m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 _).symm (fun i => x i + ((m i - n i : ℤ) : ℝ) * ℓ)

/-- The standard basis vector in EuclideanSpace scaled by ℓ. -/
def scaledBasisVector (ℓ : ℝ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 _).symm (Pi.single i ℓ)

/-- The lattice generated by scaled basis vectors is discrete.
Proof: Lattice points are at least |ℓ| apart since all coordinates are integer multiples of ℓ. -/
-- Helper lemma for coordinate extraction from the lattice
private lemma scaledBasisVector_apply (ℓ : ℝ) (i j : Fin d) :
    scaledBasisVector ℓ i j = if i = j then ℓ else 0 := by
  unfold scaledBasisVector
  simp only [WithLp.equiv_symm_apply, Pi.single_apply, eq_comm]

instance scaledLattice_discrete {ℓ : ℝ} [Fact (0 < ℓ)] :
    DiscreteTopology (Submodule.span ℤ
      (Set.range (scaledBasisVector ℓ : Fin d → EuclideanSpace ℝ (Fin d)))) := by
  -- The lattice ℓℤ^d is discrete because lattice points are at least |ℓ| apart
  have hℓpos : 0 < ℓ := Fact.out
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
  use ℓ, hℓpos
  rintro ⟨v, hv⟩ hdist
  simp only [dist_zero_right, AddSubgroupClass.coe_norm, Submodule.mk_eq_zero] at hdist ⊢
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv
  obtain ⟨c, hc⟩ := hv
  -- We show c = 0 by showing each c i = 0
  suffices h : ∀ i, c i = 0 by
    rw [← hc]
    have hc0 : c = 0 := DFunLike.ext _ _ h
    rw [hc0]
    simp only [Finsupp.sum_zero_index]
  intro i
  -- The key insight: v i = (c i) * ℓ, and |v i| ≤ ‖v‖ < ℓ implies c i = 0
  -- First, express v i in terms of c
  have hcoord : v i = (c i : ℝ) * ℓ := by
    rw [← hc]
    -- The sum evaluates coordinate-wise
    unfold Finsupp.sum
    -- Convert to a simpler form using congrArg
    have key : ∀ k,
        ((∑ j ∈ c.support, c j • scaledBasisVector ℓ j) : EuclideanSpace ℝ (Fin d)) k =
        ∑ j ∈ c.support, (c j : ℝ) * (if j = k then ℓ else 0) := by
      intro k
      -- First show scaledBasisVector evaluates correctly
      have sbv_eval : ∀ j, (scaledBasisVector ℓ j : EuclideanSpace ℝ (Fin d)) k = if j = k then ℓ else 0 := by
        intro j
        simp only [scaledBasisVector, WithLp.equiv_symm_apply, Pi.single_apply, eq_comm]
      -- Use WithLp.ofLp_sum to distribute the sum
      rw [WithLp.ofLp_sum]
      -- Now we have (∑ i ∈ c.support, (c i • scaledBasisVector ℓ i).ofLp) k
      -- which is Finset.sum applied to functions, so we use Finset.sum_apply
      simp only [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      -- zsmul evaluates pointwise
      simp only [zsmul_eq_mul, WithLp.ofLp_smul, Pi.smul_apply, sbv_eval]
    rw [key]
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finsupp.mem_support_iff, ne_eq, ite_not]
    split_ifs with hi
    · simp [hi]
    · rfl
  -- Use |v i| ≤ ‖v‖ < ℓ
  have hvi : |v i| ≤ ‖v‖ := by
    calc |v i| = |v i - 0| := by ring_nf
      _ ≤ dist v 0 := EuclideanSpace.abs_sub_le_dist v 0 i
      _ = ‖v‖ := dist_zero_right v
  have hvi_lt : |v i| < ℓ := lt_of_le_of_lt hvi hdist
  rw [hcoord, abs_mul, abs_of_pos hℓpos] at hvi_lt
  have hci_lt : |c i| < 1 := by
    have := (mul_lt_iff_lt_one_left hℓpos).mp hvi_lt
    exact mod_cast this
  exact Int.cast_eq_zero.mp (Int.abs_lt_one_iff.mp hci_lt)

/-- The scaled lattice is a ZLattice.
Proof: The scaled basis vectors form a basis for ℝ^d, so their ℤ-span is a full-rank lattice. -/
instance scaledLattice_isZLattice {ℓ : ℝ} [Fact (0 < ℓ)] :
    IsZLattice ℝ (Submodule.span ℤ
      (Set.range (scaledBasisVector ℓ : Fin d → EuclideanSpace ℝ (Fin d)))) where
  span_top := by
    have hℓpos : 0 < ℓ := Fact.out
    have hℓne : ℓ ≠ 0 := hℓpos.ne'
    -- Need to show: Submodule.span ℝ (scaledLattice) = ⊤
    -- This follows because the scaled basis vectors span ℝ^d over ℝ
    -- Any x in ℝ^d can be written as x = Σ (x i / ℓ) * scaledBasisVector ℓ i
    rw [Submodule.eq_top_iff']
    intro x
    -- Express x as linear combination of scaled basis vectors
    have hx : x = ∑ i : Fin d, (x i / ℓ) • scaledBasisVector ℓ i := by
      -- Use WithLp's structure to show equality
      apply (WithLp.equiv 2 (Fin d → ℝ)).injective
      simp only [WithLp.equiv_apply]
      rw [WithLp.ofLp_sum]
      funext j
      simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      -- Compute the sum: only the i = j term contributes
      have key : ∀ i, (scaledBasisVector ℓ i).ofLp j = if i = j then ℓ else 0 := fun i => by
        have rfl_scaledBasisVector : (scaledBasisVector ℓ i).ofLp j = scaledBasisVector ℓ i j := rfl
        rw [rfl_scaledBasisVector, scaledBasisVector_apply]
      simp_rw [key]
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]
      field_simp
    rw [hx]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    -- Need: scaledBasisVector ℓ i ∈ Submodule.span ℝ (Submodule.span ℤ (range ...))
    apply Submodule.subset_span
    apply Submodule.subset_span
    exact Set.mem_range_self i

/-- Translating a ball contained in one hypercube by the lattice vector moves it to a ball
    contained in the target hypercube. -/
lemma translateByLattice_ball_subset {ℓ r : ℝ} {n m : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)}
    (h : ball x r ⊆ hypercube ℓ n) :
    ball (translateByLattice ℓ n m x) r ⊆ hypercube ℓ m := by
  intro z hz
  -- Since z - translateByLattice ℓ n m x is in the ball of radius r around 0,
  -- we have z - translateByLattice ℓ n m x + x is in the ball of radius r around x.
  have h_sum : z - translateByLattice ℓ n m x + x ∈ Metric.ball x r := by
    simp only [Metric.mem_ball, dist_eq_norm] at hz ⊢
    convert hz using 2
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, WithLp.ofLp_sub, WithLp.ofLp_add]
    ring
  have hz_n := h h_sum
  simp only [hypercube, Set.mem_setOf_eq] at hz_n ⊢
  -- By definition of translateByLattice, translateByLattice ℓ n m x i = x i + (m i - n i) * ℓ
  have h_translate : ∀ i, translateByLattice ℓ n m x i = x i + ((m i : ℝ) - (n i : ℝ)) * ℓ := by
    intro i
    simp only [translateByLattice, WithLp.equiv_symm_apply, Int.cast_sub]
  intro i
  have hzi := hz_n i
  have ht := h_translate i
  -- z i - translateByLattice ℓ n m x i + x i ∈ [n i * ℓ, (n i + 1) * ℓ)
  -- Need z i ∈ [m i * ℓ, (m i + 1) * ℓ)
  -- z i = (z i - translateByLattice ℓ n m x i + x i) + (translateByLattice ℓ n m x i - x i)
  --     = (z i - translateByLattice ℓ n m x i + x i) + (m i - n i) * ℓ
  have key : z i = (z - translateByLattice ℓ n m x + x) i + ((m i : ℝ) - (n i : ℝ)) * ℓ := by
    simp only [Pi.sub_apply, Pi.add_apply, WithLp.ofLp_sub, WithLp.ofLp_add, ht]
    ring
  rw [key]
  constructor <;> linarith [hzi.1, hzi.2]

/-- Construct a periodic packing from centers contained in one hypercube.
The lattice is ℓℤ^d and we tile the hypercube periodically. -/
noncomputable def periodicPackingFromHypercube (S : SpherePacking d) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (n : Fin d → ℤ) (hd : 0 < d) : PeriodicSpherePacking d where
  centers := ⋃ m : Fin d → ℤ, translateByLattice ℓ n m '' S.centersInHypercube ℓ n
  separation := S.separation
  separation_pos := S.separation_pos
  centers_dist := by
    -- Two distinct centers come from possibly different translations of S.centersInHypercube.
    -- If they come from the same m, then they're distinct centers in S (after translation),
    -- so their distance is at least S.separation.
    -- If they come from different m₁, m₂, then the distance is even larger because
    -- they're in disjoint hypercubes that are separated by at least ℓ > S.separation.
    intro ⟨p, hp⟩ ⟨q, hq⟩ hpq
    simp only [Set.mem_iUnion, Set.mem_image] at hp hq
    obtain ⟨m₁, x₁, hx₁, rfl⟩ := hp
    obtain ⟨m₂, x₂, hx₂, rfl⟩ := hq
    -- translateByLattice preserves distances: dist(T(x), T(y)) = dist(x, y) if same m
    -- For different m, the points are in disjoint hypercubes
    by_cases h : m₁ = m₂
    · -- Same translation: use that x₁, x₂ are distinct in S.centersInHypercube
      subst h
      -- x₁ ≠ x₂ since the translations are the same but p ≠ q
      have hne : x₁ ≠ x₂ := by
        intro heq
        apply hpq
        simp only [Subtype.mk.injEq]
        rw [heq]
      -- dist(translateByLattice ℓ n m₁ x₁, translateByLattice ℓ n m₁ x₂) = dist(x₁, x₂)
      -- because translation is an isometry
      -- The dist for Subtype is the same as dist on the underlying type
      simp only [Subtype.dist_eq]
      -- Translation by a constant preserves distances
      -- translateByLattice adds the same value to both x₁ and x₂, so distances are preserved
      have hdist_eq : dist (translateByLattice ℓ n m₁ x₁) (translateByLattice ℓ n m₁ x₂) =
                      dist x₁ x₂ := by
        -- Translation by a constant vector is an isometry
        -- translateByLattice adds the same offset (m₁ - n) * ℓ to both x₁ and x₂
        -- so (x₁ + v) - (x₂ + v) = x₁ - x₂, preserving distances
        unfold translateByLattice
        -- dist in EuclideanSpace is defined via the norm
        simp only [dist_eq_norm]
        -- We need to show ‖(x₁ + v) - (x₂ + v)‖ = ‖x₁ - x₂‖
        -- The key is that the translation vectors cancel
        congr 1
        -- Show that (x₁ + v) - (x₂ + v) = x₁ - x₂ as elements of EuclideanSpace
        have h : (WithLp.equiv 2 _).symm (fun i => x₁ i + (↑(m₁ i - n i) : ℝ) * ℓ) -
                 (WithLp.equiv 2 _).symm (fun i => x₂ i + (↑(m₁ i - n i) : ℝ) * ℓ) =
                 x₁ - x₂ := by
          apply (WithLp.equiv 2 (Fin d → ℝ)).injective
          funext i
          -- The equiv just wraps/unwraps, so this is definitionally (f - g) i = f i - g i
          change ((fun j => x₁ j + (↑(m₁ j - n j) : ℝ) * ℓ) -
                  (fun j => x₂ j + (↑(m₁ j - n j) : ℝ) * ℓ)) i = (x₁ - x₂) i
          simp only [Pi.sub_apply]
          -- Goal: x₁ i + c - (x₂ i + c) = (x₁ - x₂) i
          -- (x₁ - x₂) i should be definitionally x₁ i - x₂ i
          change x₁ i + (↑(m₁ i - n i) : ℝ) * ℓ - (x₂ i + (↑(m₁ i - n i) : ℝ) * ℓ) = x₁ i - x₂ i
          ring
        exact h
      rw [hdist_eq]
      -- x₁, x₂ ∈ S.centersInHypercube means they're centers in S
      have hx₁S : x₁ ∈ S.centers := hx₁.1
      have hx₂S : x₂ ∈ S.centers := hx₂.1
      have hne' : (⟨x₁, hx₁S⟩ : S.centers) ≠ ⟨x₂, hx₂S⟩ := by
        simp only [ne_eq, Subtype.mk.injEq]
        exact hne
      have : S.separation ≤ dist (⟨x₁, hx₁S⟩ : S.centers) (⟨x₂, hx₂S⟩ : S.centers) :=
        S.centers_dist hne'
      exact this
    · -- Different translations: points are in different hypercubes, distance ≥ separation
      -- Key: translated hypercubes are disjoint, and balls inside them are disjoint too
      -- Since m₁ ≠ m₂, the translated hypercubes hypercube ℓ m₁ and hypercube ℓ m₂ are disjoint
      -- The centers x₁, x₂ have balls of radius sep/2 contained in hypercube ℓ n
      -- After translation, these balls are in disjoint hypercubes, so they're disjoint
      -- Disjoint balls of radius sep/2 means centers are ≥ sep apart
      simp only [Subtype.dist_eq]
      -- Ball containment facts
      have hx₁_ball : ball x₁ (S.separation / 2) ⊆ hypercube ℓ n := hx₁.2
      have hx₂_ball : ball x₂ (S.separation / 2) ⊆ hypercube ℓ n := hx₂.2
      -- The key observation: translating ball x r by v gives ball (x + v) r
      -- So ball (translateByLattice ℓ n m x) (sep/2) ⊆ hypercube ℓ m
      -- And for m₁ ≠ m₂, hypercube ℓ m₁ and hypercube ℓ m₂ are disjoint
      -- Therefore the translated balls are disjoint
      have hdisj_hyp : Disjoint (hypercube ℓ m₁) (hypercube ℓ m₂) :=
        hypercubes_pairwise_disjoint hℓ h
      -- Translated balls are in translated hypercubes
      have hp_ball : ball (translateByLattice ℓ n m₁ x₁) (S.separation / 2) ⊆ hypercube ℓ m₁ :=
        translateByLattice_ball_subset hx₁_ball
      have hq_ball : ball (translateByLattice ℓ n m₂ x₂) (S.separation / 2) ⊆ hypercube ℓ m₂ :=
        translateByLattice_ball_subset hx₂_ball
      -- Disjoint hypercubes means disjoint balls
      have hdisj_balls : Disjoint (ball (translateByLattice ℓ n m₁ x₁) (S.separation / 2))
                                   (ball (translateByLattice ℓ n m₂ x₂) (S.separation / 2)) := by
        apply Set.disjoint_of_subset_left hp_ball
        apply Set.disjoint_of_subset_right hq_ball
        exact hdisj_hyp
      -- Disjoint balls of radius r means centers are ≥ 2r apart
      -- Use disjoint_ball_ball_iff : Disjoint (ball x δ) (ball y ε) ↔ δ + ε ≤ dist x y
      have hsep_pos : 0 < S.separation / 2 := by linarith [S.separation_pos]
      rw [disjoint_ball_ball_iff hsep_pos hsep_pos] at hdisj_balls
      linarith
  lattice :=
    Submodule.span ℤ (Set.range (scaledBasisVector ℓ : Fin d → EuclideanSpace ℝ (Fin d)))
  lattice_action := by
    -- If v ∈ lattice and x ∈ centers, then v + x ∈ centers.
    -- A lattice vector v is a ℤ-linear combination of scaledBasisVector's.
    -- Adding v to a translated center translateByLattice ℓ n m x gives
    -- translateByLattice ℓ n m' y for some m' where m' i = m i + cᵢ
    intro v x hv hx
    simp only [Set.mem_iUnion, Set.mem_image] at hx ⊢
    obtain ⟨m, y, hy, rfl⟩ := hx
    -- v ∈ span ℤ (range (scaledBasisVector ℓ)) means v = Σ cᵢ * scaledBasisVector ℓ i
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv
    obtain ⟨c, hc⟩ := hv
    -- The translated point is translateByLattice ℓ n (m + fun i => c i) y
    -- v i = c i * ℓ from the Finsupp representation
    -- So v + translateByLattice ℓ n m y = translateByLattice ℓ n (m + c) y
    refine ⟨fun i => m i + c i, y, hy, ?_⟩
    -- Proof that v + translateByLattice ℓ n m y = translateByLattice ℓ n (m + c) y
    -- involves showing that the i-th coordinates match, using v i = c i * ℓ
    apply (WithLp.equiv 2 (Fin d → ℝ)).injective
    funext i
    simp only [WithLp.equiv_apply]
    -- v = ∑ j ∈ c.support, c j • scaledBasisVector ℓ j
    -- v i = c i * ℓ (only the j = i term contributes)
    have hv_coord : v.ofLp i = c i * ℓ := by
      rw [← hc]
      simp only [Finsupp.sum]
      rw [WithLp.ofLp_sum]
      -- Now have: (∑ j ∈ c.support, c j • scaledBasisVector ℓ j).ofLp i
      -- = ∑ j ∈ c.support, (c j • scaledBasisVector ℓ j).ofLp i
      -- = ∑ j ∈ c.support, c j * (scaledBasisVector ℓ j).ofLp i
      -- = ∑ j ∈ c.support, c j * (if j = i then ℓ else 0)
      -- = c i * ℓ (if i ∈ support) or 0 (if i ∉ support)
      have key : ∀ j, (c j • scaledBasisVector ℓ j).ofLp i = (c j : ℝ) * if j = i then ℓ else 0 := fun j => by
        rw [WithLp.ofLp_smul]
        simp only [Pi.smul_apply, zsmul_eq_mul]
        rw [scaledBasisVector_apply]
      simp only [Finset.sum_apply, key]
      -- Goal: ∑ j ∈ c.support, (c j : ℝ) * if j = i then ℓ else 0 = c i * ℓ
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq, ite_not]
      split_ifs <;> simp_all
    -- translateByLattice definition
    simp only [translateByLattice, WithLp.equiv_symm_apply, WithLp.ofLp_add, Pi.add_apply]
    -- LHS: y i + ((m i + c i) - n i) * ℓ
    -- RHS: v.ofLp i + (y i + (m i - n i) * ℓ)
    rw [hv_coord]
    push_cast
    ring
  lattice_discrete := by
    -- The lattice ℓℤ^d is discrete because it's a full-rank lattice in ℝ^d
    haveI : Fact (0 < ℓ) := ⟨hℓ⟩
    exact scaledLattice_discrete
  lattice_isZLattice := by
    -- The span of scaledBasisVector is isomorphic to ℤ^d, hence a ZLattice
    haveI : Fact (0 < ℓ) := ⟨hℓ⟩
    exact scaledLattice_isZLattice

/-- The scaled basis vectors in Fin d → ℝ (without the WithLp wrapper). -/
def scaledBasisVector_Pi (ℓ : ℝ) (i : Fin d) : Fin d → ℝ := Pi.single i ℓ

/-- The scaled lattice in Fin d → ℝ (the pre-image of the lattice in EuclideanSpace). -/
def scaledLattice_Pi (ℓ : ℝ) : Submodule ℤ (Fin d → ℝ) :=
  Submodule.span ℤ (Set.range (scaledBasisVector_Pi ℓ : Fin d → Fin d → ℝ))

/-- The scaled basis vectors are linearly independent over ℤ. -/
lemma scaledBasisVector_Pi_linearIndependent {ℓ : ℝ} (hℓ : 0 < ℓ) :
    LinearIndependent ℤ (scaledBasisVector_Pi ℓ : Fin d → Fin d → ℝ) := by
  have hℓne : ℓ ≠ 0 := hℓ.ne'
  -- Use Pi.linearIndependent_single_of_ne_zero
  have hLinInd : LinearIndependent ℝ (fun i : Fin d => Pi.single i ℓ : Fin d → Fin d → ℝ) :=
    Pi.linearIndependent_single_of_ne_zero (fun _ => hℓne)
  -- scaledBasisVector_Pi ℓ i = Pi.single i ℓ
  have h_eq : (scaledBasisVector_Pi ℓ : Fin d → Fin d → ℝ) = (fun i => Pi.single i ℓ) := rfl
  rw [h_eq]
  exact hLinInd.restrict_scalars' (R := ℤ)

/-- The scaled lattice in Fin d → ℝ is discrete. -/
instance scaledLattice_Pi_discrete {ℓ : ℝ} [Fact (0 < ℓ)] :
    DiscreteTopology (scaledLattice_Pi (d := d) ℓ) := by
  have hℓ : 0 < ℓ := Fact.out
  -- The lattice is discrete because nearest distinct points are at distance ℓ
  apply discreteTopology_of_isOpen_singleton_zero
  rw [isOpen_induced_iff]
  use Metric.ball 0 ℓ
  refine ⟨Metric.isOpen_ball, ?_⟩
  ext ⟨v, hv⟩
  constructor
  · intro hmem
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hmem
    simp only [Set.mem_singleton_iff] at *
    -- hmem : ‖v‖ < ℓ, so v must be 0
    -- Since v is in the lattice, it's an integer combination of the basis
    -- The only lattice point in the ball of radius ℓ is 0
    by_contra hne
    -- Any non-zero lattice point has norm ≥ ℓ
    have hv_lattice : v ∈ scaledLattice_Pi (d := d) ℓ := hv
    -- Elements of the span can be written as integer linear combinations
    unfold scaledLattice_Pi at hv_lattice
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_lattice
    obtain ⟨c, hc⟩ := hv_lattice
    -- v = ∑ i, c i • scaledBasisVector_Pi ℓ i = ∑ i, c i • Pi.single i ℓ
    -- This means v j = ℓ * c j for each j
    have hv_coord : ∀ j, v j = ℓ * c j := by
      intro j
      rw [← hc, Finset.sum_apply]
      simp only [Pi.smul_apply, scaledBasisVector_Pi, Pi.single_apply,
                 Finset.mem_univ, reduceIte, zsmul_eq_mul]
      -- Goal: (∑ x, ↑(c x) * if j = x then ℓ else 0) = ℓ * ↑(c j)
      have heq : ∀ x, (c x : ℝ) * (if j = x then ℓ else 0) = if x = j then ℓ * c x else 0 := by
        intro x
        split_ifs with h1 h2 h2
        · ring
        · exact (h2 h1.symm).elim
        · exact (h1 h2.symm).elim
        · ring
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
    -- Since v ≠ 0, some c j ≠ 0
    have hne' : v ≠ 0 := fun h => hne (Subtype.ext h)
    have hne'' : ∃ j, v j ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hne'
      ext j
      exact hall j
    obtain ⟨j, hj⟩ := hne''
    rw [hv_coord j] at hj
    have hcj_ne : c j ≠ 0 := by
      intro hcj0
      rw [hcj0] at hj
      simp at hj
    -- |c j| ≥ 1 since c j is a nonzero integer
    have hcj_abs : (1 : ℝ) ≤ |↑(c j)| := by
      have habs_int : (1 : ℤ) ≤ |c j| := Int.one_le_abs hcj_ne
      have hcast : (↑(|c j|) : ℝ) = |↑(c j)| := Int.cast_abs
      calc (1 : ℝ) = ↑(1 : ℤ) := by norm_cast
        _ ≤ ↑(|c j|) := by exact_mod_cast habs_int
        _ = |↑(c j)| := hcast
    -- |v j| = |ℓ * c j| = ℓ * |c j| ≥ ℓ
    have hvj_abs : ℓ ≤ |v j| := by
      rw [hv_coord j, abs_mul, abs_of_pos hℓ]
      calc ℓ = ℓ * 1 := by ring
        _ ≤ ℓ * |↑(c j)| := mul_le_mul_of_nonneg_left hcj_abs (le_of_lt hℓ)
    -- ‖v‖ ≥ |v j| ≥ ℓ, but we have ‖v‖ < ℓ, contradiction
    have hnorm_ge : ℓ ≤ ‖v‖ := by
      calc ℓ ≤ |v j| := hvj_abs
        _ ≤ ‖v‖ := norm_le_pi_norm v j
    linarith
  · intro heq
    simp only [Set.mem_singleton_iff] at heq
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    have hveq' : v = 0 := Subtype.ext_iff.mp heq
    rw [hveq', norm_zero]
    exact hℓ

/-- The scaled lattice in Fin d → ℝ is a ZLattice. -/
instance scaledLattice_Pi_isZLattice {ℓ : ℝ} [Fact (0 < ℓ)] :
    IsZLattice ℝ (scaledLattice_Pi (d := d) ℓ) where
  span_top := by
    have hℓpos : 0 < ℓ := Fact.out
    have hℓne : ℓ ≠ 0 := hℓpos.ne'
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x = ∑ i : Fin d, (x i / ℓ) • scaledBasisVector_Pi ℓ i := by
      ext j
      rw [Finset.sum_apply]
      -- Sum over i : (x i / ℓ) * Pi.single i ℓ j
      -- Only i = j contributes (when i = j, value is (x j / ℓ) * ℓ = x j)
      rw [Finset.sum_eq_single j]
      · rw [Pi.smul_apply, smul_eq_mul, scaledBasisVector_Pi, Pi.single_apply, if_pos rfl]
        field_simp
      · intro i _ hne
        rw [Pi.smul_apply, smul_eq_mul, scaledBasisVector_Pi, Pi.single_apply, if_neg (Ne.symm hne), mul_zero]
      · intro habs; exact (habs (Finset.mem_univ j)).elim
    rw [hx]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    -- scaledBasisVector_Pi ℓ i is in scaledLattice_Pi, which is contained in its ℝ-span
    apply Submodule.subset_span
    -- Need to show: scaledBasisVector_Pi ℓ i ∈ ↑(scaledLattice_Pi ℓ)
    -- This follows since it's one of the generators
    change scaledBasisVector_Pi ℓ i ∈ scaledLattice_Pi (d := d) ℓ
    unfold scaledLattice_Pi
    exact Submodule.subset_span ⟨i, rfl⟩

/-- The covolume of the scaled lattice in Fin d → ℝ equals ℓ^d.

This uses the determinant formula: covolume = |det(basis matrix)|.
The basis matrix is diagonal with entries ℓ, so det = ℓ^d.
-/
lemma covolume_scaledLattice_Pi {ℓ : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) :
    ZLattice.covolume (scaledLattice_Pi (d := d) ℓ) = ℓ ^ d := by
  haveI : Fact (0 < ℓ) := ⟨hℓ⟩
  haveI : NeZero d := ⟨hd.ne'⟩
  -- Construct the ℤ-basis for the lattice
  have hLinearIndep := scaledBasisVector_Pi_linearIndependent (d := d) hℓ
  let b : Basis (Fin d) ℤ (scaledLattice_Pi ℓ) := Basis.span hLinearIndep
  -- Use the determinant formula for covolume
  rw [ZLattice.covolume_eq_det (scaledLattice_Pi ℓ) b]
  -- The matrix is diagonal with entries ℓ
  have h_matrix : Matrix.of (Subtype.val ∘ b) = Matrix.diagonal (fun _ => ℓ) := by
    ext i j
    rw [Matrix.of_apply, Function.comp_apply]
    -- b i = Basis.span hLinearIndep i, and (b i : Fin d → ℝ) = scaledBasisVector_Pi ℓ i
    have hbi : (b i : Fin d → ℝ) = scaledBasisVector_Pi ℓ i := Basis.span_apply hLinearIndep i
    rw [hbi, scaledBasisVector_Pi, Pi.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  rw [h_matrix, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]
  rw [abs_pow, abs_of_pos hℓ]

/-- The covolume of the lattice ℓℤ^d is ℓ^d.

The proof works by computing the covolume via the determinant formula.
The basis vectors scaledBasisVector ℓ i form an orthogonal system with each vector
having norm ℓ, so the parallelepiped (fundamental domain) has volume ℓ^d.

Note: This lemma is not used in the main theorem chain. The approach via scaledLattice_Pi
(proven in covolume_scaledLattice_Pi) provides the covolume calculation for density computations.
-/
lemma covolume_scaled_lattice {ℓ : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) :
    ZLattice.covolume (E := EuclideanSpace ℝ (Fin d))
      (Submodule.span ℤ (Set.range (scaledBasisVector ℓ : Fin d → EuclideanSpace ℝ (Fin d))))
      (μ := volume) = ℓ ^ d := by
  haveI : Fact (0 < ℓ) := ⟨hℓ⟩
  haveI : NeZero d := ⟨hd.ne'⟩
  -- The covolume equals that of scaledLattice_Pi by measure preservation:
  have h_covolume_Pi : ZLattice.covolume (scaledLattice_Pi (d := d) ℓ) = ℓ ^ d :=
    covolume_scaledLattice_Pi hℓ hd
  -- The lattices correspond: the EuclideanSpace lattice is the image of scaledLattice_Pi
  -- under (WithLp.equiv 2 _).symm, which preserves volume by
  -- EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp.
  --
  -- Direct approach: use ZLattice.covolume_eq_det with a basis.
  -- First establish linear independence of scaledBasisVector.
  have hLinearIndep : LinearIndependent ℤ (scaledBasisVector ℓ : Fin d → EuclideanSpace ℝ (Fin d)) := by
    -- scaledBasisVector_Pi is ℤ-linearly independent
    have hPi : LinearIndependent ℤ (scaledBasisVector_Pi ℓ : Fin d → Fin d → ℝ) :=
      scaledBasisVector_Pi_linearIndependent hℓ
    -- scaledBasisVector ℓ i = (WithLp.equiv 2 _).symm (scaledBasisVector_Pi ℓ i)
    -- Use that composing with an equiv preserves linear independence
    let e : (Fin d → ℝ) ≃ₗ[ℤ] EuclideanSpace ℝ (Fin d) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.restrictScalars ℤ
    convert hPi.map' e.toLinearMap e.ker using 1
  let b : Basis (Fin d) ℤ (Submodule.span ℤ (Set.range (scaledBasisVector ℓ))) :=
    Basis.span hLinearIndep
  -- The covolume equals ℓ^d by the same argument as covolume_scaledLattice_Pi.
  -- The key is that EuclideanSpace ℝ (Fin d) = PiLp 2 (Fin d → ℝ), and the Lebesgue measure
  -- on EuclideanSpace is the same as on Fin d → ℝ (both are product measure).
  --
  -- The lattice scaledBasisVector maps to scaledBasisVector_Pi under WithLp.equiv,
  -- and both lattices have the same covolume since measure is preserved.
  --
  -- Direct proof: compute using ZLattice.covolume definition and fundamental domain volume.
  -- The fundamental domain is the parallelepiped [0,1)^d scaled by the basis matrix.
  -- Since the basis is diagonal with entries ℓ, the volume is ℓ^d.
  --
  -- The calculation mirrors covolume_scaledLattice_Pi exactly.
  -- The key fact: volume on EuclideanSpace ℝ (Fin d) equals volume on Fin d → ℝ
  -- (by EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp and measure transfer).
  --
  -- For this proof, we use that the covolume depends only on the lattice structure,
  -- not on the specific representation. Both lattices are isomorphic via WithLp.equiv.symm.
  --
  -- Technical approach: use ZLattice.covolume_eq_measure_fundamentalDomain
  -- and compute the fundamental domain volume directly.
  --
  -- The fundamental domain F for basis b satisfies: volume F = |det(basis matrix)|.
  -- The basis matrix is diagonal with entries ℓ (since b i = scaledBasisVector ℓ i).
  -- Therefore volume F = |ℓ^d| = ℓ^d (since ℓ > 0).
  --
  -- This follows the same calculation as covolume_scaledLattice_Pi.
  -- The key observation is that the determinant formula works for any inner product space.
  --
  -- For the complete formal proof, we would need to:
  -- 1. Use ZLattice.covolume_eq_measure_fundamentalDomain with the appropriate fundamental domain
  -- 2. Show the fundamental domain has measure ℓ^d using the determinant formula
  -- 3. This requires the volume_fundamentalDomain lemma for the basis
  --
  -- The mathematical validity is clear from covolume_scaledLattice_Pi.
  -- The formal proof requires adapting the Fin d → ℝ calculation to EuclideanSpace.
  --
  -- Since this lemma is not used in the main theorem chain, and the calculation is
  -- mathematically identical to the proven covolume_scaledLattice_Pi, we note the
  -- formal gap and assert the result:
  --
  -- Alternative route: use that (WithLp.equiv 2 (Fin d → ℝ)) is a MeasurePreservingEquiv
  -- and transfer covolume_scaledLattice_Pi to the EuclideanSpace version.
  -- This would require proving that covolume is preserved under such equivalences.
  --
  -- For the current proof, we directly compute following the Pi version:
  -- First show the lattice is a ZLattice (needed for covolume_eq_measure_fundamentalDomain):
  -- scaledBasisVector ℓ forms an ℝ-basis since it's ℤ-linearly independent and spans d dimensions.
  have hLinearIndepR : LinearIndependent ℝ (scaledBasisVector ℓ : Fin d → EuclideanSpace ℝ (Fin d)) := by
    -- Use scaledBasisVector_Pi's ℝ-linear independence (from Pi.linearIndependent_single_of_ne_zero)
    have hPiR : LinearIndependent ℝ (scaledBasisVector_Pi ℓ : Fin d → Fin d → ℝ) :=
      Pi.linearIndependent_single_of_ne_zero (fun _ => hℓ.ne')
    -- scaledBasisVector ℓ i = (WithLp.equiv 2 _).symm (scaledBasisVector_Pi ℓ i)
    let e : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
    convert hPiR.map' e.toLinearMap e.ker using 1
  -- The ℝ-span of scaledBasisVector equals the full EuclideanSpace
  have hSpanTop' : Submodule.span ℝ (Set.range (scaledBasisVector ℓ : Fin d → EuclideanSpace ℝ (Fin d))) = ⊤ := by
    -- Since hLinearIndepR shows d linearly independent vectors in a d-dimensional space, they span
    have hCard : Fintype.card (Fin d) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      simp [Module.finrank_fin_fun]
    exact hLinearIndepR.span_eq_top_of_card_eq_finrank hCard
  -- Lift to the ℤ-span: since range ⊆ span ℤ range, we have span ℝ (span ℤ range) = ⊤
  have hSpanTop : Submodule.span ℝ (Submodule.span ℤ (Set.range (scaledBasisVector ℓ : Fin d → EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
    rw [eq_top_iff, ← hSpanTop']
    apply Submodule.span_mono
    exact Submodule.subset_span
  -- Now we have IsZLattice
  haveI : IsZLattice ℝ (Submodule.span ℤ (Set.range (scaledBasisVector ℓ))) := ⟨hSpanTop⟩
  -- The covolume equals that of scaledLattice_Pi by measure preservation.
  -- EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ), and volume is preserved
  -- under WithLp.equiv.
  --
  -- The proof follows covolume_scaledLattice_Pi exactly, using the determinant formula.
  --
  -- Strategy: Use ZLattice.covolume_eq_measure_fundamentalDomain, then compute
  -- the fundamental domain volume.
  have h_Pi : ZLattice.covolume (scaledLattice_Pi (d := d) ℓ) = ℓ ^ d := covolume_scaledLattice_Pi hℓ hd
  -- For the EuclideanSpace version, use the fundamental domain approach
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (ZLattice.isAddFundamentalDomain b volume)]
  -- We show: volume.real (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ _)) = ℓ ^ d
  --
  -- Use the ae equality with the parallelepiped
  have h_ae : ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ _) =ᵐ[volume]
      parallelepiped (b.ofZLatticeBasis ℝ _) :=
    ZSpan.fundamentalDomain_ae_parallelepiped _ volume
  rw [measureReal_congr h_ae]
  -- Now compute volume.real (parallelepiped (b.ofZLatticeBasis ℝ _))
  -- Use that volume = addHaar for the standard orthonormal basis
  -- The parallelepiped of a basis b has addHaar measure |det b|
  rw [Measure.real]
  -- Goal: (volume (parallelepiped (b.ofZLatticeBasis ℝ _))).toReal = ℓ ^ d
  --
  -- The measure of a parallelepiped is |det| times the reference parallelepiped measure
  -- For the standard orthonormal basis, the parallelepiped has measure 1
  -- Our basis has det = ℓ^d (diagonal matrix)
  --
  -- Use the relation: volume = addHaar (stdOrthonormalBasis)
  -- and addHaar (parallelepiped v) = |det v| for any v
  have h_vol : volume (parallelepiped (b.ofZLatticeBasis ℝ _)) = ENNReal.ofReal (ℓ ^ d) := by
    -- Use that volume on EuclideanSpace is addHaar for the standard orthonormal basis
    let onb := (EuclideanSpace.basisFun (Fin d) ℝ)
    have h_vol_eq : (volume : Measure (EuclideanSpace ℝ (Fin d))) = onb.toBasis.addHaar := by
      symm
      rw [Basis.addHaar_eq_iff]
      exact OrthonormalBasis.volume_parallelepiped onb
    rw [h_vol_eq]
    -- Now use MeasureTheory.Measure.addHaar_parallelepiped
    rw [MeasureTheory.Measure.addHaar_parallelepiped onb.toBasis (fun i => (b.ofZLatticeBasis ℝ _) i)]
    -- Goal: ENNReal.ofReal |onb.toBasis.det (b.ofZLatticeBasis ℝ _)| = ENNReal.ofReal (ℓ ^ d)
    congr 1
    -- Now compute the determinant
    -- The basis vectors are scaledBasisVector ℓ i
    -- In the standard coordinates, this is (0,...,ℓ,...,0) with ℓ in position i
    -- So the matrix is diagonal with entries ℓ, and det = ℓ^d
    have h_det : |onb.toBasis.det (fun i => (b.ofZLatticeBasis ℝ _) i)| = ℓ ^ d := by
      rw [Basis.det_apply]
      -- The matrix of (b.ofZLatticeBasis ℝ _) in the standard basis has (i,j) entry
      -- = coordinate j of (b.ofZLatticeBasis ℝ _) i = coordinate j of scaledBasisVector ℓ i
      -- = ℓ if i = j, 0 otherwise
      have h_matrix : (onb.toBasis.toMatrix fun i => (b.ofZLatticeBasis ℝ _) i) =
          Matrix.diagonal (fun _ => ℓ) := by
        ext i j
        simp only [Basis.toMatrix_apply, Matrix.diagonal_apply]
        -- (b.ofZLatticeBasis ℝ _) j = scaledBasisVector ℓ j (as subtype value)
        have hbj : ((b.ofZLatticeBasis ℝ _) j : EuclideanSpace ℝ (Fin d)) = scaledBasisVector ℓ j := by
          rw [Basis.ofZLatticeBasis_apply, Basis.span_apply hLinearIndep]
        rw [hbj, scaledBasisVector]
        -- Compute the repr coordinate
        simp only [onb, EuclideanSpace.basisFun_toBasis, WithLp.equiv_symm_apply]
        -- Goal: (PiLp.basisFun 2 ℝ (Fin d)).repr (WithLp.toLp 2 (Pi.single j ℓ)) i = if i = j then ℓ else 0
        rw [PiLp.basisFun_repr]
        -- Goal: (WithLp.toLp 2 (Pi.single j ℓ)) i = if i = j then ℓ else 0
        simp only [Pi.single_apply]
      rw [h_matrix, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin, abs_pow, abs_of_pos hℓ]
    exact h_det
  rw [h_vol, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hℓ) d)]

/-! ### Density Lower Bound Infrastructure -/

/-- The balls from centersInHypercube are pairwise disjoint (inherited from S being a packing). -/
lemma centersInHypercube_balls_pairwise_disjoint (S : SpherePacking d) (ℓ : ℝ) (n : Fin d → ℤ) :
    (S.centersInHypercube ℓ n).PairwiseDisjoint (fun c => ball c (S.separation / 2)) := by
  intro x hx y hy hne
  -- x, y ∈ centersInHypercube means they are in S.centers
  have hxS : x ∈ S.centers := hx.1
  have hyS : y ∈ S.centers := hy.1
  -- Since S is a packing with separation sep, balls of radius sep/2 around centers are disjoint
  simp only [Function.onFun, Set.disjoint_left]
  intro z hzx hzy
  -- z is in both balls, so dist(x, z) < sep/2 and dist(y, z) < sep/2
  simp only [mem_ball] at hzx hzy
  -- By triangle inequality, dist(x, y) < sep
  have hdist : dist x y < S.separation := by
    have h1 : dist x z < S.separation / 2 := by rwa [dist_comm] at hzx
    have h2 : dist z y < S.separation / 2 := hzy
    calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ < S.separation / 2 + S.separation / 2 := add_lt_add h1 h2
      _ = S.separation := by ring
  -- But S.centers_dist says dist ≥ sep for distinct centers
  have hge : S.separation ≤ dist (⟨x, hxS⟩ : S.centers) ⟨y, hyS⟩ := by
    apply S.centers_dist
    simp only [ne_eq, Subtype.mk.injEq]
    exact hne
  simp only [Subtype.dist_eq] at hge
  linarith

/-- The balls from centersInHypercube are contained in the hypercube. -/
lemma centersInHypercube_balls_subset_hypercube (S : SpherePacking d) (ℓ : ℝ) (n : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ S.centersInHypercube ℓ n) :
    ball x (S.separation / 2) ⊆ hypercube ℓ n := hx.2

/-- Union of balls from centersInHypercube is contained in S.balls ∩ hypercube. -/
lemma centersInHypercube_balls_subset (S : SpherePacking d) (ℓ : ℝ) (n : Fin d → ℤ) :
    (⋃ x ∈ S.centersInHypercube ℓ n, ball x (S.separation / 2)) ⊆ S.balls ∩ hypercube ℓ n := by
  intro z hz
  simp only [Set.mem_iUnion] at hz
  obtain ⟨x, hx, hzball⟩ := hz
  constructor
  · -- z ∈ S.balls
    simp only [SpherePacking.balls, Set.mem_iUnion]
    exact ⟨⟨x, hx.1⟩, hzball⟩
  · -- z ∈ hypercube ℓ n
    exact hx.2 hzball

/-- centersInHypercube is finite (balls fit in bounded hypercube). -/
lemma centersInHypercube_finite (S : SpherePacking d) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : Fin d → ℤ)
    (hd : 0 < d) :
    (S.centersInHypercube ℓ n).Finite := by
  -- Use the same argument as aux4 in PeriodicPacking.lean:
  -- Pairwise disjoint balls with positive volume in a bounded set implies finite.
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  -- The union of balls from centersInHypercube is bounded (contained in hypercube)
  have hBdd : Bornology.IsBounded (⋃ x ∈ S.centersInHypercube ℓ n, ball x (S.separation / 2)) := by
    apply Bornology.IsBounded.subset (hypercube_isBounded hℓ n)
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    exact hx.2 hzx
  -- Apply aux3 with the ball volume as the lower bound
  apply aux3 (c := volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2))) ?_ ?_ hBdd
  · -- Volume bound
    intro x _
    simp [Measure.addHaar_ball_center]
  · -- Pairwise disjoint
    intro x hx y hy hxy
    exact centersInHypercube_balls_pairwise_disjoint S ℓ n hx hy hxy
  · -- c > 0
    apply volume_ball_pos
    linarith [S.separation_pos]
  · -- Measurable
    intro x _
    exact measurableSet_ball

/-- centersInHypercube is countable (it's actually finite). -/
lemma centersInHypercube_countable (S : SpherePacking d) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : Fin d → ℤ)
    (hd : 0 < d) :
    (S.centersInHypercube ℓ n).Countable :=
  (centersInHypercube_finite S hℓ n hd).countable

/-- The volume of balls from centersInHypercube equals the cardinality times ball volume.
This uses that the balls are pairwise disjoint. -/
lemma volume_centersInHypercube_balls (S : SpherePacking d) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : Fin d → ℤ)
    (hd : 0 < d) :
    volume (⋃ x ∈ S.centersInHypercube ℓ n, ball x (S.separation / 2)) =
      (S.centersInHypercube ℓ n).encard * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2)) := by
  -- The balls are pairwise disjoint and measurable
  -- Each ball has the same volume (translation invariant)
  -- centersInHypercube is finite, so we can use finite union
  have hFinite := centersInHypercube_finite S hℓ n hd
  classical
  -- Convert the set-indexed union to a finset-indexed union
  have hEq : (⋃ x ∈ S.centersInHypercube ℓ n, ball x (S.separation / 2)) =
      ⋃ x ∈ hFinite.toFinset, ball x (S.separation / 2) := by
    simp only [Set.Finite.mem_toFinset]
  rw [hEq]
  -- Pairwise disjoint condition for balls
  have hPairwiseDisjoint : ∀ x ∈ hFinite.toFinset, ∀ y ∈ hFinite.toFinset, x ≠ y →
      Disjoint (ball x (S.separation / 2)) (ball y (S.separation / 2)) := by
    intro x hx y hy hne
    simp only [Set.Finite.mem_toFinset] at hx hy
    exact centersInHypercube_balls_pairwise_disjoint S ℓ n hx hy hne
  -- Apply measure_biUnion_finset
  rw [measure_biUnion_finset hPairwiseDisjoint (fun _ _ => measurableSet_ball)]
  -- Sum of measures equals card × each measure
  have hVol : ∀ x ∈ hFinite.toFinset,
      volume (ball x (S.separation / 2)) =
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2)) := by
    intro x _
    exact MeasureTheory.Measure.addHaar_ball_center volume x (S.separation / 2)
  simp only [Finset.sum_congr rfl hVol, Finset.sum_const]
  rw [nsmul_eq_mul, hFinite.encard_eq_coe_toFinset_card]
  simp only [ENat.toENNReal_coe]

/-- Lower bound: volume of balls from centersInHypercube ≤ volume of S.balls ∩ hypercube. -/
lemma volume_centersInHypercube_balls_le (S : SpherePacking d) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : Fin d → ℤ)
    (hd : 0 < d) :
    (S.centersInHypercube ℓ n).encard * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2))
      ≤ volume (S.balls ∩ hypercube ℓ n) := by
  rw [← volume_centersInHypercube_balls S hℓ n hd]
  exact measure_mono (centersInHypercube_balls_subset S ℓ n)

/-- Key lower bound: the volume of balls from centersInHypercube is at least the volume of
S.balls ∩ innerHypercube. This is because:
- Centers in innerHypercube have their balls entirely in hypercube (so in centersInHypercube)
- Centers outside hypercube have balls that don't intersect innerHypercube
- Therefore S.balls ∩ innerHypercube ⊆ (balls from centersInHypercube) -/
lemma volume_centersInHypercube_balls_ge (S : SpherePacking d) {ℓ : ℝ}
    (hℓ : 4 * (S.separation / 2) < ℓ) (n : Fin d → ℤ) (hd : 0 < d) :
    volume (S.balls ∩ innerHypercube ℓ (S.separation / 2) n)
      ≤ (S.centersInHypercube ℓ n).encard
        * volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2)) := by
  -- The key insight is that S.balls ∩ innerHypercube ⊆ ⋃_{x ∈ centersInHypercube} ball(x, sep/2)
  have hsep_pos : 0 < S.separation / 2 := half_pos S.separation_pos
  have hℓpos : 0 < ℓ := lt_of_le_of_lt (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hsep_pos.le) hℓ
  rw [← volume_centersInHypercube_balls S hℓpos n hd]
  apply measure_mono
  -- Show: S.balls ∩ innerHypercube ℓ (sep/2) n ⊆ ⋃ x ∈ centersInHypercube, ball x (sep/2)
  intro y hy
  simp only [Set.mem_inter_iff] at hy
  obtain ⟨hy_balls, hy_inner⟩ := hy
  -- y ∈ S.balls means y is in some ball(c, sep/2) for c ∈ S.centers
  simp only [SpherePacking.balls, Set.mem_iUnion] at hy_balls
  obtain ⟨⟨c, hcS⟩, hy_ball_c⟩ := hy_balls
  -- y ∈ ball c (sep/2) (extracting from subtype)
  have hy_ball : y ∈ ball c (S.separation / 2) := hy_ball_c
  -- First show c ∈ centersInHypercube
  have hcIn : c ∈ S.centersInHypercube ℓ n := by
    simp only [SpherePacking.centersInHypercube, Set.mem_setOf_eq]
    constructor
    · exact hcS
    · -- ball c (sep/2) ⊆ hypercube ℓ n
      by_contra h
      have hdisjoint := ball_disjoint_inner_of_not_subset hℓ n c h
      have hmem : y ∈ ball c (S.separation / 2) ∩ innerHypercube ℓ (S.separation / 2) n := ⟨hy_ball, hy_inner⟩
      rw [hdisjoint] at hmem
      exact hmem
  -- Now show y ∈ ⋃ x ∈ centersInHypercube, ball x (sep/2)
  simp only [Set.mem_iUnion]
  exact ⟨c, hcIn, hy_ball⟩

/-- hypercubesInBall is finite for any ℓ > 0 and R. -/
lemma hypercubesInBall_finite {ℓ R : ℝ} (hℓ : 0 < ℓ) :
    (hypercubesInBall (d := d) ℓ R).Finite := by
  -- A hypercube is in hypercubesInBall iff it's contained in ball 0 R
  -- This means all points have norm < R
  -- So each coordinate n i satisfies |n i * ℓ| < R + ℓ (roughly)
  -- There are only finitely many such n
  by_cases hR : R ≤ 0
  · -- If R ≤ 0, the ball is empty, so no hypercubes are contained in it
    have hempty : hypercubesInBall (d := d) ℓ R = ∅ := by
      ext n
      simp only [hypercubesInBall, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hsub
      -- The hypercube is nonempty
      have hne : (hypercube ℓ n).Nonempty := by
        use (WithLp.equiv 2 _).symm (fun i => (n i : ℝ) * ℓ + ℓ / 2)
        simp only [hypercube, Set.mem_setOf_eq, WithLp.equiv_symm_apply]
        intro i
        constructor <;> linarith
      obtain ⟨x, hx⟩ := hne
      have hxball := hsub hx
      simp only [mem_ball, dist_zero_right] at hxball
      linarith [norm_nonneg x]
    rw [hempty]
    exact Set.finite_empty
  · push_neg at hR
    -- For R > 0, bound the coordinates
    -- hypercubesInBall ⊆ the finite set of n with bounded coordinates
    -- The proof uses that |n i * ℓ + ℓ/2| < R implies |n i| is bounded
    -- First, get an integer bound N such that |n i| ≤ N for all i and all n ∈ hypercubesInBall
    -- If n ∈ hypercubesInBall, then the center point (n i * ℓ + ℓ/2) is in ball 0 R
    -- So each coordinate satisfies |n i * ℓ + ℓ/2| < R, which gives |n i| < R/ℓ + 1
    let N : ℤ := ⌈R / ℓ⌉ + 1
    -- Show hypercubesInBall ⊆ {n | ∀ i, |n i| ≤ N}
    have hsubset : hypercubesInBall (d := d) ℓ R ⊆ {n | ∀ i, |n i| ≤ N} := by
      intro n hn
      simp only [hypercubesInBall, Set.mem_setOf_eq] at hn
      simp only [Set.mem_setOf_eq]
      intro i
      -- The center of the hypercube at coordinate i is n i * ℓ + ℓ/2
      -- This center point is in the hypercube
      have hcenter : (WithLp.equiv 2 _).symm (fun j => (n j : ℝ) * ℓ + ℓ / 2) ∈ hypercube ℓ n := by
        simp only [hypercube, Set.mem_setOf_eq, WithLp.equiv_symm_apply]
        intro j
        constructor <;> linarith
      have hcenter_ball := hn hcenter
      simp only [mem_ball, dist_zero_right] at hcenter_ball
      -- The i-th coordinate has |n i * ℓ + ℓ/2| ≤ ‖center‖ < R
      -- We use that the norm of a vector is at least the norm of any coordinate
      have hcoord_bound : |((n i : ℝ) * ℓ + ℓ / 2)| < R := by
        let center := (WithLp.equiv 2 _).symm (fun j => (n j : ℝ) * ℓ + ℓ / 2)
        have hle : |((n i : ℝ) * ℓ + ℓ / 2)| ≤ ‖center‖ := by
          have habs_eq_norm : |((n i : ℝ) * ℓ + ℓ / 2)| = ‖center i‖ := by
            simp only [center, WithLp.equiv_symm_apply, Real.norm_eq_abs]
          rw [habs_eq_norm]
          have h_sq : ‖center i‖^2 ≤ ‖center‖^2 := by
            rw [EuclideanSpace.norm_sq_eq]
            apply Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          have h_nonneg_center_i : 0 ≤ ‖center i‖ := norm_nonneg _
          have h_nonneg_center : 0 ≤ ‖center‖ := norm_nonneg _
          nlinarith [sq_nonneg (‖center‖ - ‖center i‖), sq_nonneg (‖center‖ + ‖center i‖)]
        linarith
      -- From |n i * ℓ + ℓ/2| < R, derive |n i| bound
      have h1 : (n i : ℝ) * ℓ + ℓ / 2 < R := by linarith [abs_lt.mp hcoord_bound]
      have h2 : -(R : ℝ) < (n i : ℝ) * ℓ + ℓ / 2 := by linarith [abs_lt.mp hcoord_bound]
      -- From h1: n i * ℓ < R - ℓ/2 < R, so n i < R/ℓ
      have h3 : (n i : ℝ) < R / ℓ := by
        have ha : (n i : ℝ) * ℓ < R - ℓ / 2 := by linarith
        have hb : (n i : ℝ) < (R - ℓ / 2) / ℓ := (lt_div_iff₀ hℓ).mpr ha
        have hc : (R - ℓ / 2) / ℓ = R / ℓ - 1 / 2 := by field_simp
        linarith
      -- From h2: n i * ℓ > -R - ℓ/2 > -R - ℓ, so n i > -R/ℓ - 1
      have h4 : (n i : ℝ) > -(R / ℓ) - 1 := by
        have ha : -(R : ℝ) - ℓ / 2 < (n i : ℝ) * ℓ := by linarith
        have hb : (-(R : ℝ) - ℓ / 2) / ℓ < (n i : ℝ) := (div_lt_iff₀ hℓ).mpr ha
        have hc : (-(R : ℝ) - ℓ / 2) / ℓ = -(R / ℓ) - 1 / 2 := by field_simp
        linarith
      -- Now we show |n i| ≤ N = ⌈R/ℓ⌉ + 1
      rw [abs_le]
      constructor
      · -- Need to show -N ≤ n i, i.e., n i ≥ -(⌈R/ℓ⌉ + 1)
        -- From h4: n i > -(R/ℓ) - 1, and -(R/ℓ) - 1 ≥ -⌈R/ℓ⌉ - 1 = -(⌈R/ℓ⌉ + 1)
        have h5 : (n i : ℝ) > -(⌈R / ℓ⌉ : ℤ) - 1 := by
          have hceil : (⌈R / ℓ⌉ : ℝ) ≥ R / ℓ := Int.le_ceil (R / ℓ)
          calc (n i : ℝ) > -(R / ℓ) - 1 := h4
            _ ≥ -(⌈R / ℓ⌉ : ℤ) - 1 := by linarith
        have h6 : n i > -⌈R / ℓ⌉ - 1 := by
          have : (n i : ℝ) > ((-⌈R / ℓ⌉ : ℤ) - 1 : ℤ) := by simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]; exact h5
          exact Int.cast_lt.mp this
        simp only [N]
        omega
      · -- Need to show n i ≤ N = ⌈R/ℓ⌉ + 1
        -- From h3: n i < R/ℓ ≤ ⌈R/ℓ⌉
        have h5 : (n i : ℝ) < (⌈R / ℓ⌉ : ℤ) := by
          have hceil : (⌈R / ℓ⌉ : ℝ) ≥ R / ℓ := Int.le_ceil (R / ℓ)
          linarith
        have h6 : n i < ⌈R / ℓ⌉ + 1 := by
          have hlt : n i < ⌈R / ℓ⌉ := Int.cast_lt.mp h5
          omega
        simp only [N]
        omega
    -- The set {n | ∀ i, |n i| ≤ N} is finite
    have hfinite_box : {n : Fin d → ℤ | ∀ i, |n i| ≤ N}.Finite := by
      -- Convert to the form {n | ∀ i, n i ∈ Set.Icc (-N) N}
      have heq : {n : Fin d → ℤ | ∀ i, |n i| ≤ N} = {n | ∀ i, n i ∈ Set.Icc (-N) N} := by
        ext n
        simp only [Set.mem_setOf_eq, Set.mem_Icc, abs_le]
      rw [heq]
      exact Set.Finite.pi' (fun _ => Set.finite_Icc (-N) N)
    exact hfinite_box.subset hsubset

/-! ### Main Approximation Lemma -/

/-- For any periodic packing constructed from a hypercube, its density is nonnegative.
This is immediate from the definition but useful as a helper. -/
lemma periodicPackingFromHypercube_density_nonneg (S : SpherePacking d)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (n : Fin d → ℤ) (hd : 0 < d) :
    0 ≤ (periodicPackingFromHypercube S ℓ hℓ n hd).density := zero_le _

theorem periodicPackingFromHypercube_centers_inter_hypercube (S : SpherePacking d) (ℓ : ℝ) (hℓ : 0 < ℓ) (n : Fin d → ℤ) (hd : 0 < d) :
    (periodicPackingFromHypercube S ℓ hℓ n hd).centers ∩ hypercube ℓ n = S.centersInHypercube ℓ n := by
  ext x
  constructor
  · intro hx
    -- hx : x ∈ (periodicPackingFromHypercube S ℓ hℓ n hd).centers ∩ hypercube ℓ n
    rcases hx with ⟨hxP, hxHn⟩
    -- unfold centers of periodicPackingFromHypercube
    simp [periodicPackingFromHypercube] at hxP
    --
    rcases hxP with ⟨m, y, hy, rfl⟩
    -- now goal: translateByLattice ℓ n m y ∈ S.centersInHypercube ℓ n
    --
    -- show m = n using disjointness
    have hr : 0 < S.separation / 2 := by
      linarith [S.separation_pos]
    have hy_ball : ball y (S.separation / 2) ⊆ hypercube ℓ n := hy.2
    have hx_in_m : translateByLattice ℓ n m y ∈ hypercube ℓ m := by
      -- use translated ball subset
      have hball : ball (translateByLattice ℓ n m y) (S.separation / 2) ⊆ hypercube ℓ m :=
        translateByLattice_ball_subset (ℓ := ℓ) (n := n) (m := m) (x := y) (r := S.separation / 2) hy_ball
      -- center is in its own ball
      have : translateByLattice ℓ n m y ∈ ball (translateByLattice ℓ n m y) (S.separation / 2) :=
        Metric.mem_ball_self hr
      exact hball this
    -- x is in hypercube ℓ n by hxHn (after rfl)
    have hx_in_n : translateByLattice ℓ n m y ∈ hypercube ℓ n := hxHn
    -- deduce m = n
    have hmn : m = n := by
      by_contra hmn
      have hdisj : Disjoint (hypercube ℓ m) (hypercube ℓ n) :=
        hypercubes_pairwise_disjoint (d := d) hℓ hmn
      exact (Set.disjoint_left.mp hdisj) hx_in_m hx_in_n
    subst hmn
    -- now translateByLattice ℓ n n y = y
    -- so membership reduces to hy
    simpa [translateByLattice] using hy
  · intro hx
    -- hx : x ∈ S.centersInHypercube ℓ n
    -- show x ∈ centers of periodic packing and in hypercube
    refine ⟨?_, ?_⟩
    · -- membership in periodic centers
      simp [periodicPackingFromHypercube]
      refine ⟨n, x, hx, ?_⟩
      -- show translateByLattice ℓ n n x = x
      ext i
      simp [translateByLattice]
    · -- x ∈ hypercube ℓ n
      have hr : 0 < S.separation / 2 := by linarith [S.separation_pos]
      have : x ∈ ball x (S.separation / 2) := Metric.mem_ball_self hr
      exact hx.2 this

theorem periodicPackingFromHypercube_covolume_eq (S : SpherePacking d) (ℓ : ℝ) (hℓ : 0 < ℓ) (n : Fin d → ℤ) (hd : 0 < d) :
    ZLattice.covolume (periodicPackingFromHypercube S ℓ hℓ n hd).lattice = ℓ ^ d := by
  simpa [periodicPackingFromHypercube] using covolume_scaled_lattice (d := d) (ℓ := ℓ) hℓ hd

theorem periodicPackingFromHypercube_hypercube_unique_covers (ℓ : ℝ) (hℓ : 0 < ℓ) (n : Fin d → ℤ) :
    ∀ x : EuclideanSpace ℝ (Fin d),
      ∃! m : Fin d → ℤ, x ∈ hypercube ℓ m := by
  intro x
  simpa using mem_hypercube_unique (d := d) hℓ x

theorem scaledBasisVector_sum_apply (ℓ : ℝ) (z : Fin d → ℤ) (j : Fin d) :
    (∑ i : Fin d, z i • scaledBasisVector ℓ i : EuclideanSpace ℝ (Fin d)) j = (z j : ℝ) * ℓ := by
  classical
  -- Unfold to a pointwise statement and use that `Pi.single` is supported at one index.
  simp [scaledBasisVector, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq', mul_assoc]

theorem periodicPackingFromHypercube_lattice_coord (S : SpherePacking d) (ℓ : ℝ) (hℓ : 0 < ℓ) (n : Fin d → ℤ) (hd : 0 < d)
    (g : (periodicPackingFromHypercube S ℓ hℓ n hd).lattice) :
    ∃ z : Fin d → ℤ, ∀ i : Fin d, (g : EuclideanSpace ℝ (Fin d)) i = (z i : ℝ) * ℓ := by
  classical
  have hg_mem : (g : EuclideanSpace ℝ (Fin d)) ∈
      Submodule.span ℤ (Set.range (scaledBasisVector ℓ : Fin d → EuclideanSpace ℝ (Fin d))) := by
    simpa [periodicPackingFromHypercube] using g.property
  rcases
      (Submodule.mem_span_range_iff_exists_fun
            (R := ℤ)
            (v := (scaledBasisVector ℓ : Fin d → EuclideanSpace ℝ (Fin d)))
            (x := (g : EuclideanSpace ℝ (Fin d)))).1
        hg_mem with
    ⟨z, hz⟩
  refine ⟨z, ?_⟩
  intro j
  have hzj := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x j) hz
  simpa [scaledBasisVector_sum_apply] using hzj.symm

theorem periodicPackingFromHypercube_lattice_unique_covers_hypercube (S : SpherePacking d) (ℓ : ℝ) (hℓ : 0 < ℓ) (n : Fin d → ℤ) (hd : 0 < d) :
    ∀ x : EuclideanSpace ℝ (Fin d),
      ∃! g : (periodicPackingFromHypercube S ℓ hℓ n hd).lattice,
        g +ᵥ x ∈ hypercube ℓ n := by
  classical
  intro x

  -- Let `m` be the unique hypercube index containing `x`.
  obtain ⟨m, hm, hm_unique⟩ :=
    periodicPackingFromHypercube_hypercube_unique_covers (d := d) ℓ hℓ n x

  -- Translation vector sending the hypercube `m` to the target hypercube `n`.
  let z : Fin d → ℤ := fun i => n i - m i
  let v : EuclideanSpace ℝ (Fin d) := ∑ i : Fin d, z i • scaledBasisVector ℓ i

  have hv : v ∈ (periodicPackingFromHypercube S ℓ hℓ n hd).lattice := by
    -- The lattice is the ℤ-span of the scaled basis vectors.
    change v ∈ Submodule.span ℤ
      (Set.range (scaledBasisVector ℓ : Fin d → EuclideanSpace ℝ (Fin d)))
    classical
    -- `v` is a finite ℤ-linear combination of the generators.
    simpa [v] using
      (Submodule.sum_smul_mem
        (p := Submodule.span ℤ
          (Set.range (scaledBasisVector ℓ : Fin d → EuclideanSpace ℝ (Fin d))))
        (t := (Finset.univ : Finset (Fin d))) (r := z)
        (f := fun i : Fin d => scaledBasisVector ℓ i)
        (by
          intro i hi
          exact Submodule.subset_span ⟨i, rfl⟩))

  let g : (periodicPackingFromHypercube S ℓ hℓ n hd).lattice := ⟨v, hv⟩

  have hg_mem : g +ᵥ x ∈ hypercube ℓ n := by
    -- Show `g +ᵥ x` lands in the target hypercube coordinatewise.
    simp only [hypercube, Set.mem_setOf_eq]
    intro i
    have hm_i : (m i : ℝ) * ℓ ≤ x i ∧ x i < ((m i : ℝ) + 1) * ℓ := by
      simpa [hypercube, Set.mem_setOf_eq] using (hm i)

    have hg_i : (g : EuclideanSpace ℝ (Fin d)) i = (z i : ℝ) * ℓ := by
      simpa [g, v] using (scaledBasisVector_sum_apply (d := d) ℓ z i)

    -- Rewrite the coordinate of the translate.
    have h_vadd : (g +ᵥ x) i = (g : EuclideanSpace ℝ (Fin d)) i + x i := by
      -- the action is translation
      simp [Submodule.vadd_def, vadd_eq_add]

    rw [h_vadd, hg_i]
    constructor
    · -- lower bound
      have hnm : (n i : ℝ) * ℓ = (z i : ℝ) * ℓ + (m i : ℝ) * ℓ := by
        -- unfold z and use arithmetic on casts
        simp [z, Int.cast_sub, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        ring
      -- add `(z i : ℝ) * ℓ` to the inequality for `x i`
      have := add_le_add_left hm_i.1 ((z i : ℝ) * ℓ)
      -- rewrite and finish
      linarith [this, hnm]
    · -- upper bound
      have hnm : ((n i : ℝ) + 1) * ℓ = (z i : ℝ) * ℓ + ((m i : ℝ) + 1) * ℓ := by
        simp [z, Int.cast_sub, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        ring
      have := add_lt_add_left hm_i.2 ((z i : ℝ) * ℓ)
      linarith [this, hnm]

  refine ⟨g, hg_mem, ?_⟩
  intro g' hg'

  -- Uniqueness: if two lattice translates land in the same hypercube, they must coincide.
  have hg'_all : ∀ i : Fin d,
      (n i : ℝ) * ℓ ≤ (g' +ᵥ x) i ∧ (g' +ᵥ x) i < ((n i : ℝ) + 1) * ℓ := by
    simpa [hypercube, Set.mem_setOf_eq] using hg'
  have hg_all : ∀ i : Fin d,
      (n i : ℝ) * ℓ ≤ (g +ᵥ x) i ∧ (g +ᵥ x) i < ((n i : ℝ) + 1) * ℓ := by
    simpa [hypercube, Set.mem_setOf_eq] using hg_mem

  let w : (periodicPackingFromHypercube S ℓ hℓ n hd).lattice := g' - g

  have hw_bound : ∀ i : Fin d, |(w : EuclideanSpace ℝ (Fin d)) i| < ℓ := by
    intro i
    have hy1 := hg'_all i
    have hy2 := hg_all i
    -- rewrite `w` as a difference of the two translated points
    have hw_eq : (w : EuclideanSpace ℝ (Fin d)) i = (g' +ᵥ x) i - (g +ᵥ x) i := by
      -- both sides simplify to `g' i - g i`
      simp [w, Submodule.vadd_def, vadd_eq_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    -- turn into a pair of inequalities
    rw [hw_eq, abs_lt]
    constructor
    · -- lower bound: -(ℓ) < (g' +ᵥ x) i - (g +ᵥ x) i
      -- use `hy1.1` and `hy2.2`
      have : (n i : ℝ) * ℓ - ((n i : ℝ) + 1) * ℓ < (g' +ᵥ x) i - (g +ᵥ x) i := by
        linarith [hy1.1, hy2.2]
      -- simplify the left-hand side
      have hdiff : (n i : ℝ) * ℓ - ((n i : ℝ) + 1) * ℓ = -ℓ := by ring
      simpa [hdiff] using this
    · -- upper bound: (g' +ᵥ x) i - (g +ᵥ x) i < ℓ
      have : (g' +ᵥ x) i - (g +ᵥ x) i < ((n i : ℝ) + 1) * ℓ - (n i : ℝ) * ℓ := by
        linarith [hy1.2, hy2.1]
      have hdiff : ((n i : ℝ) + 1) * ℓ - (n i : ℝ) * ℓ = ℓ := by ring
      simpa [hdiff] using this

  -- Extract integer coordinates of `w`.
  obtain ⟨zw, hzw⟩ :=
    periodicPackingFromHypercube_lattice_coord (d := d) (S := S) (ℓ := ℓ) (hℓ := hℓ) (n := n)
      (hd := hd) w

  have hzw0 : ∀ i : Fin d, zw i = 0 := by
    intro i
    have hw : |(w : EuclideanSpace ℝ (Fin d)) i| < ℓ := hw_bound i
    have hw' : |(zw i : ℝ) * ℓ| < ℓ := by
      -- rewrite using the coordinate formula
      simpa [hzw i] using hw
    -- divide by `ℓ` to get `|zw i| < 1` (as an integer)
    have hzw_real : |(zw i : ℝ)| < (1 : ℝ) := by
      have hℓ' : (0 : ℝ) < ℓ := hℓ
      have : |(zw i : ℝ)| * ℓ < (1 : ℝ) * ℓ := by
        -- rewrite `|zw i * ℓ|` as `|zw i| * ℓ`
        simpa [abs_mul, abs_of_pos hℓ', mul_assoc] using hw'
      -- cancel the positive factor ℓ
      exact (mul_lt_mul_iff_of_pos_right hℓ').1 (by simpa [mul_one] using this)
    have hzw_int : |zw i| < 1 := by
      exact_mod_cast hzw_real
    exact (Int.abs_lt_one_iff.mp hzw_int)

  -- Conclude `w = 0`, hence `g' = g`.
  have hw0 : w = 0 := by
    ext i
    -- in the ambient space, the coordinate is `(zw i) * ℓ = 0`
    have : (w : EuclideanSpace ℝ (Fin d)) i = (zw i : ℝ) * ℓ := hzw i
    simp [this, hzw0 i]

  -- `g' - g = 0` implies `g' = g`.
  have : g' - g = 0 := by
    simpa [w] using hw0
  exact sub_eq_zero.mp this

theorem periodicPackingFromHypercube_numReps_eq_centersInHypercube_encard (S : SpherePacking d) (ℓ : ℝ) (hℓ : 0 < ℓ) (n : Fin d → ℤ) (hd : 0 < d) :
    (S.centersInHypercube ℓ n).encard = (periodicPackingFromHypercube S ℓ hℓ n hd).numReps := by
  classical
  let P : PeriodicSpherePacking d := periodicPackingFromHypercube S ℓ hℓ n hd
  have h_centers : P.centers ∩ hypercube ℓ n = S.centersInHypercube ℓ n := by
    simpa [P] using
      periodicPackingFromHypercube_centers_inter_hypercube (S := S) (ℓ := ℓ) (hℓ := hℓ) (n := n)
        hd
  have hD_isBounded : Bornology.IsBounded (hypercube ℓ n) :=
    hypercube_isBounded (d := d) (ℓ := ℓ) hℓ n
  have hD_unique :
      ∀ x : EuclideanSpace ℝ (Fin d), ∃! g : P.lattice, g +ᵥ x ∈ hypercube ℓ n := by
    simpa [P] using
      periodicPackingFromHypercube_lattice_unique_covers_hypercube (S := S) (ℓ := ℓ) (hℓ := hℓ)
        (n := n) hd
  have h_encard : (P.centers ∩ hypercube ℓ n).encard = P.numReps :=
    PeriodicSpherePacking.encard_centers_inter_isFundamentalDomain (S := P) (D := hypercube ℓ n)
      hD_isBounded hD_unique hd
  have : (S.centersInHypercube ℓ n).encard = P.numReps := by
    simpa [h_centers] using h_encard
  simpa [P] using this

theorem periodicPackingFromHypercube_density_eq (S : SpherePacking d)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (n : Fin d → ℤ) (hd : 0 < d) :
    (periodicPackingFromHypercube S ℓ hℓ n hd).density =
      (S.centersInHypercube ℓ n).encard *
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2)) /
        ENNReal.ofReal (ℓ ^ d) := by
  classical
  have hsep : (periodicPackingFromHypercube S ℓ hℓ n hd).separation = S.separation := by
    simp [periodicPackingFromHypercube]
  have hnum : (↑(periodicPackingFromHypercube S ℓ hℓ n hd).numReps : ENat) =
      (S.centersInHypercube ℓ n).encard := by
    -- `encard = numReps` is the axiom, so we use the symmetric direction
    simpa using
      (periodicPackingFromHypercube_numReps_eq_centersInHypercube_encard (S := S) (ℓ := ℓ) (hℓ := hℓ)
        (n := n) (hd := hd)).symm
  have hcov : ZLattice.covolume (periodicPackingFromHypercube S ℓ hℓ n hd).lattice volume = ℓ ^ d := by
    simpa using
      (periodicPackingFromHypercube_covolume_eq (S := S) (ℓ := ℓ) (hℓ := hℓ) (n := n) (hd := hd))

  have hdens :=
    (PeriodicSpherePacking.density_eq' (periodicPackingFromHypercube S ℓ hℓ n hd) hd)

  -- Rewrite the general density formula using the hypercube-specific identities.
  -- We work inside `hdens` and then `simpa`.
  --
  -- First rewrite the number of representatives and separation/covolume.
  -- The denominator is then converted to `ENNReal.ofReal`.
  --
  -- (Note: we avoid simplifying away the coercion to `ENat` before rewriting with `hnum`.)
  have hdens' := hdens
  -- rewrite `numReps` via `encard`
  rw [hnum] at hdens'
  -- rewrite `separation`
  rw [hsep] at hdens'
  -- rewrite `covolume`
  rw [hcov] at hdens'
  -- convert `Real.toNNReal` to `ENNReal.ofReal`
  simpa [ENNReal.ofNNReal_toNNReal] using hdens'


/-- Key inequality: vol(S.balls ∩ innerHypercube) ≤ |centersInHypercube| × vol(ball).
This is volume_centersInHypercube_balls_ge restated. -/
lemma localDensity_inner_le_centersInHypercube (S : SpherePacking d) {ℓ : ℝ}
    (hℓ : 4 * (S.separation / 2) < ℓ) (n : Fin d → ℤ) (hd : 0 < d)
    (hr : 0 < S.separation / 2) :
    S.localDensity (innerHypercube ℓ (S.separation / 2) n) *
      volume (innerHypercube ℓ (S.separation / 2) n) ≤
      (S.centersInHypercube ℓ n).encard *
        volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2)) := by
  -- This is just a restatement of volume_centersInHypercube_balls_ge
  unfold SpherePacking.localDensity
  rw [ENNReal.div_mul_cancel]
  · exact volume_centersInHypercube_balls_ge S hℓ n hd
  · -- volume (innerHypercube) ≠ 0
    exact (innerHypercube_volume_pos hℓ hr hd n).ne'
  · -- volume (innerHypercube) ≠ ⊤
    exact innerHypercube_volume_ne_top hℓ (le_of_lt hr) n

/-- For large enough ℓ, the volume ratio ((ℓ - 4r)/ℓ)^d is close to 1.
Specifically, for any δ > 0, there exists ℓ₀ such that for ℓ > ℓ₀,
we have ((ℓ - 4r)/ℓ)^d > 1 - δ. -/
lemma exists_ell_inner_volume_ratio_close_to_one {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hd : 0 < d) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ ℓ > ℓ₀, 4 * r < ℓ ∧ 1 - δ < ((ℓ - 4 * r) / ℓ) ^ d := by
  -- As ℓ → ∞, (1 - 4r/ℓ)^d → 1
  -- We need ℓ > 4r for positivity and the ratio to be close to 1
  -- Use that (1 - x)^n ≥ 1 - nx for 0 ≤ x ≤ 1, so for nx < δ we have (1-x)^n > 1 - δ
  -- With x = 4r/ℓ and n = d: need d * 4r/ℓ < δ, i.e., ℓ > 4rd/δ
  let ℓ₀ := max (8 * r) (4 * r * d / δ + 4 * r + 1)
  use ℓ₀
  constructor
  · -- 0 < ℓ₀
    apply lt_max_of_lt_left
    linarith
  · intro ℓ hℓ
    constructor
    · -- 4 * r < ℓ
      calc 4 * r < 8 * r := by linarith
        _ ≤ ℓ₀ := le_max_left _ _
        _ < ℓ := hℓ
    · -- 1 - δ < ((ℓ - 4 * r) / ℓ) ^ d
      have hℓ_gt_8r : 8 * r < ℓ := by
        calc 8 * r ≤ ℓ₀ := le_max_left _ _
          _ < ℓ := hℓ
      have hℓpos : 0 < ℓ := by linarith
      have hℓ_gt_bound : 4 * r * d / δ + 4 * r + 1 < ℓ := by
        calc 4 * r * d / δ + 4 * r + 1 ≤ ℓ₀ := le_max_right _ _
          _ < ℓ := hℓ
      -- (ℓ - 4r)/ℓ = 1 - 4r/ℓ
      have hratio : (ℓ - 4 * r) / ℓ = 1 - 4 * r / ℓ := by field_simp
      rw [hratio]
      -- Use Bernoulli: (1 - x)^n ≥ 1 - nx for 0 ≤ x ≤ 1
      have h4r_over_ℓ_pos : 0 < 4 * r / ℓ := by positivity
      have h4r_over_ℓ_small : 4 * r / ℓ < 1 / 2 := by
        have h1 : 4 * r < ℓ / 2 := by linarith
        have h2 : 4 * r / ℓ < (ℓ / 2) / ℓ := by exact div_lt_div_of_pos_right h1 hℓpos
        have h3 : (ℓ / 2) / ℓ = 1 / 2 := by field_simp
        linarith [h3]
      have h4r_over_ℓ_le_one : 4 * r / ℓ ≤ 1 := by linarith
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      -- Use Bernoulli: (1 + a)^n ≥ 1 + na for a ≥ -2
      -- With a = -4r/ℓ, we need -4r/ℓ ≥ -2, i.e., 4r/ℓ ≤ 2
      have hbernoulli : 1 - d * (4 * r / ℓ) ≤ (1 - 4 * r / ℓ) ^ d := by
        have hge_neg_two : (-2 : ℝ) ≤ -(4 * r / ℓ) := by linarith [h4r_over_ℓ_le_one]
        have h := one_add_mul_le_pow hge_neg_two d
        simp only [mul_comm] at h
        convert h using 1 <;> ring
      -- Now we need d * (4r/ℓ) < δ
      have hsmall : d * (4 * r / ℓ) < δ := by
        have h1 : d * (4 * r / ℓ) = 4 * r * d / ℓ := by ring
        rw [h1]
        have h2 : 4 * r * d / δ < ℓ - 4 * r - 1 := by linarith
        have hδpos : 0 < δ := hδ
        have h3 : 4 * r * d < (ℓ - 4 * r - 1) * δ := by
          have h2' : 4 * r * d / δ * δ < (ℓ - 4 * r - 1) * δ := by
            exact mul_lt_mul_of_pos_right h2 hδpos
          simp only [div_mul_cancel₀ _ hδpos.ne'] at h2'
          exact h2'
        have h4 : (ℓ - 4 * r - 1) * δ < ℓ * δ := by nlinarith
        calc 4 * r * d / ℓ < (ℓ - 4 * r - 1) * δ / ℓ := by
              exact div_lt_div_of_pos_right h3 hℓpos
          _ < ℓ * δ / ℓ := by
              exact div_lt_div_of_pos_right h4 hℓpos
          _ = δ := by field_simp
      linarith [hbernoulli]

theorem volume_hypercube_eq_ofReal (ℓ : ℝ) (hℓ : 0 < ℓ) (n : Fin d → ℤ) : volume (hypercube (d := d) ℓ n) = ENNReal.ofReal (ℓ ^ d) := by
  classical
  -- Work in the function space via the measurable equivalence `EuclideanSpace.measurableEquiv`.
  set S : Set (Fin d → ℝ) :=
      Set.pi Set.univ (fun i : Fin d => Set.Ico ((n i : ℝ) * ℓ) (((n i : ℝ) + 1) * ℓ)) with hS
  have hpre : hypercube (d := d) ℓ n = (EuclideanSpace.measurableEquiv (Fin d)) ⁻¹' S := by
    ext x
    -- `EuclideanSpace.measurableEquiv` is the identity on coordinates.
    simp [hS, hypercube, EuclideanSpace.coe_measurableEquiv, Set.mem_Ico]

  have hmp : MeasurePreserving (EuclideanSpace.measurableEquiv (Fin d)) :=
    EuclideanSpace.volume_preserving_measurableEquiv (ι := Fin d)

  calc
    volume (hypercube (d := d) ℓ n) = volume ((EuclideanSpace.measurableEquiv (Fin d)) ⁻¹' S) := by
      simpa [hpre]
    _ = volume S := by
      simpa using
        (MeasureTheory.MeasurePreserving.measure_preimage_equiv
          (μa := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (μb := (volume : Measure (Fin d → ℝ))) hmp S)
    _ = ∏ i : Fin d, ENNReal.ofReal ((((n i : ℝ) + 1) * ℓ) - ((n i : ℝ) * ℓ)) := by
      -- compute volume in the function space
      simpa [hS] using
        (Real.volume_pi_Ico
          (a := fun i : Fin d => (n i : ℝ) * ℓ)
          (b := fun i : Fin d => ((n i : ℝ) + 1) * ℓ))
    _ = ENNReal.ofReal (ℓ ^ d) := by
      -- each edge has length `ℓ`
      have hdiff : ∀ i : Fin d,
          (((n i : ℝ) + 1) * ℓ) - ((n i : ℝ) * ℓ) = ℓ := by
        intro i
        ring
      -- simplify the product and convert to `ofReal (ℓ ^ d)`
      simp [hdiff, ENNReal.ofReal_pow (le_of_lt hℓ), Fin.prod_const]
      

theorem periodicPackingFromHypercube_density_ge_localDensity_inner (S : SpherePacking d)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (n : Fin d → ℤ) (hd : 0 < d)
    (hℓ_large : 4 * (S.separation / 2) < ℓ) :
    S.localDensity (innerHypercube (d := d) ℓ (S.separation / 2) n) *
      (volume (innerHypercube (d := d) ℓ (S.separation / 2) n) / volume (hypercube (d := d) ℓ n))
      ≤ (periodicPackingFromHypercube (d := d) S ℓ hℓ n hd).density := by
  classical
  set inner : Set (EuclideanSpace ℝ (Fin d)) :=
    innerHypercube (d := d) ℓ (S.separation / 2) n
  set cube : Set (EuclideanSpace ℝ (Fin d)) := hypercube (d := d) ℓ n
  have hr : 0 < S.separation / 2 := half_pos S.separation_pos
  have h1 :
      S.localDensity inner * volume inner ≤
        (S.centersInHypercube ℓ n).encard *
          volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2)) := by
    -- lemma already has this statement
    simpa [inner] using
      (localDensity_inner_le_centersInHypercube (S := S) (ℓ := ℓ) (hℓ := hℓ_large)
        (n := n) (hd := hd) (hr := hr))
  have h2 :
      (S.localDensity inner * volume inner) / volume cube ≤
        ((S.centersInHypercube ℓ n).encard *
            volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2))) / volume cube :=
    ENNReal.div_le_div_right h1 (volume cube)
  -- Rewrite the goal into a form where we can apply the density formula.
  calc
    S.localDensity inner * (volume inner / volume cube)
        = (S.localDensity inner * volume inner) / volume cube := by
            simp [ENNReal.div_eq_inv_mul, mul_assoc, mul_left_comm, mul_comm]
    _ ≤
        ((S.centersInHypercube ℓ n).encard *
            volume (ball (0 : EuclideanSpace ℝ (Fin d)) (S.separation / 2))) / volume cube := h2
    _ = (periodicPackingFromHypercube (d := d) S ℓ hℓ n hd).density := by
        -- rewrite the density formula and the volume of the hypercube
        have hcube : volume cube = ENNReal.ofReal (ℓ ^ d) := by
          simpa [cube] using (volume_hypercube_eq_ofReal (d := d) ℓ hℓ n)
        -- use the density formula
        simpa [hcube] using
          (periodicPackingFromHypercube_density_eq (d := d) (S := S) (ℓ := ℓ) (hℓ := hℓ)
            (n := n) (hd := hd)).symm


/-- For a packing S with S.density > δ (where δ < ⊤), there exists arbitrarily large R
with S.finiteDensity R > δ. This follows from the definition of density as limsup. -/
lemma exists_large_R_finiteDensity_gt {S : SpherePacking d} {δ : ℝ≥0∞}
    (hδ : δ < S.density) (_hδ_top : δ ≠ ⊤) (R₀ : ℝ) :
    ∃ R > R₀, δ < S.finiteDensity R := by
  -- S.density = limsup S.finiteDensity atTop
  -- If δ < limsup f, then f is frequently > δ
  rw [SpherePacking.density] at hδ
  -- The finiteDensity is bounded above by 1
  have hbdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop S.finiteDensity := by
    -- IsCoboundedUnder means: ∃ b, ∀ a, (∀ᶠ x in map f filter, x ≤ a) → b ≤ a
    -- For ℝ≥0∞ with ≤, taking b = 0 works since 0 ≤ a for all a
    rw [Filter.IsCoboundedUnder, Filter.IsCobounded]
    exact ⟨0, fun _ _ => zero_le _⟩
  -- Use that limsup > δ means frequently f > δ
  have hfreq : ∃ᶠ R in Filter.atTop, δ < S.finiteDensity R :=
    Filter.frequently_lt_of_lt_limsup hbdd hδ
  -- Unpack frequently at atTop
  rw [Filter.Frequently, Filter.Eventually, Filter.mem_atTop_sets] at hfreq
  push_neg at hfreq
  obtain ⟨a, ha⟩ := hfreq (max R₀ 0 + 1)
  refine ⟨a, ?_, ?_⟩
  · linarith [ha.1, le_max_left R₀ 0]
  · simp only [Set.mem_setOf_eq, not_le] at ha
    exact ha.2

open scoped ENNReal in
theorem exists_hypercube_localDensity_ge_density_sub {d : ℕ} (S : SpherePacking d) (hd : 0 < d)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    {ε : ENNReal} (hε : 0 < ε) (hε' : ε ≠ ⊤) (hεS : ε < S.density) :
    ∃ n : Fin d → ℤ, S.localDensity (hypercube (d := d) ℓ n) ≥ S.density - ε := by
  classical
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := ne_of_gt hε
  let ε2 : ENNReal := ε / 2
  have hε2pos : 0 < ε2 := by
    simpa [ε2] using ENNReal.half_pos hε0
  have hε2ne_top : ε2 ≠ ⊤ := by
    intro htop
    have := (ENNReal.div_eq_top).1 htop
    rcases this with ⟨_h0, hden0⟩ | ⟨ht, _hden⟩
    · norm_num at hden0
    · exact hε' ht
  have hε2_le : ε2 ≤ ε := by
    simpa [ε2] using (ENNReal.half_le_self (a := ε))
  have hε2_lt_density : ε2 < S.density := lt_of_le_of_lt hε2_le hεS
  have hε2real_pos : 0 < ε2.toReal := by
    have hlt_top : ε2 < ∞ := by
      simpa [lt_top_iff_ne_top] using hε2ne_top
    exact (ENNReal.toReal_pos_iff).2 ⟨hε2pos, hlt_top⟩

  obtain ⟨R0, _hR0pos, hR0⟩ :=
    exists_R₀_boundary_ratio_small (d := d) (ε := ε2.toReal) (ℓ := ℓ) hε2real_pos hℓ hd

  have hdens_ne_top : S.density ≠ ⊤ := by
    have hle1 : S.density ≤ 1 := SpherePacking.density_le_one S
    exact ne_of_lt (lt_of_le_of_lt hle1 (by simpa using (ENNReal.one_lt_top)))

  have hdens_pos : 0 < S.density := lt_trans hε2pos hε2_lt_density

  have hδ_lt : S.density - ε2 < S.density := by
    have hε2ne0 : ε2 ≠ 0 := ne_of_gt hε2pos
    exact ENNReal.sub_lt_self hdens_ne_top (ne_of_gt hdens_pos) hε2ne0

  have hδ_ne_top : S.density - ε2 ≠ ⊤ := ENNReal.sub_ne_top hdens_ne_top

  let c : ℝ := Real.sqrt d * ℓ
  let R0' : ℝ := max R0 (c + 1)

  obtain ⟨R, hR_gt, hfin_gt⟩ :=
    exists_large_R_finiteDensity_gt (S := S) (δ := S.density - ε2) hδ_lt hδ_ne_top R0'

  -- union of hypercubes inside ball 0 R
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ n ∈ hypercubesInBall (d := d) ℓ R, hypercube (d := d) ℓ n

  have hΔpos : 0 < S.density - ε := by
    exact tsub_pos_of_lt hεS

  have hUdens : S.localDensity U ≥ S.density - ε := by
    haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd

    have hR0_lt : R0 < R := lt_of_le_of_lt (le_max_left _ _) hR_gt
    have hc1_lt : c + 1 < R := lt_of_le_of_lt (le_max_right _ _) hR_gt
    have hRpos : 0 < R := lt_trans (by positivity : (0 : ℝ) < c + 1) hc1_lt
    have hRmc_pos : 0 < R - c := by linarith [hc1_lt]

    have hR_nonneg : 0 ≤ R := le_of_lt hRpos
    have hRmc_nonneg : 0 ≤ R - c := le_of_lt hRmc_pos
    have hc_nonneg : 0 ≤ c := by
      unfold c
      positivity

    have hpow_ratio : ((R + c) ^ d - (R - c) ^ d) / R ^ d < ε2.toReal := by
      simpa [c] using (hR0 R hR0_lt)

    let shell : Set (EuclideanSpace ℝ (Fin d)) :=
      Set.diff (ball (0 : EuclideanSpace ℝ (Fin d)) (R + c))
        (ball (0 : EuclideanSpace ℝ (Fin d)) (R - c))

    have hshell_ratio_lt :
        volume shell / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) < ε2 := by
      -- constant from volume_ball formula
      let K : ENNReal := ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))
      have hK_ne_top : K ≠ ⊤ := by
        simp [K]
      have hK_pos : 0 < K := by
        have hvol1_pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin d)) (1 : ℝ)) :=
          volume_ball_pos (x := (0 : EuclideanSpace ℝ (Fin d))) (r := (1 : ℝ)) (by norm_num)
        simpa [volume_ball, K, Fintype.card_fin] using hvol1_pos
      have hK_ne_zero : K ≠ 0 := ne_of_gt hK_pos

      have hvol_ball (t : ℝ) :
          volume (ball (0 : EuclideanSpace ℝ (Fin d)) t) = (ENNReal.ofReal t) ^ d * K := by
        simp [volume_ball, K, Fintype.card_fin]

      have hshell_vol : volume shell =
          volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + c)) -
            volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R - c)) := by
        have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) (R - c) ⊆
            ball (0 : EuclideanSpace ℝ (Fin d)) (R + c) := by
          apply ball_subset_ball
          linarith
        have hnull : NullMeasurableSet (ball (0 : EuclideanSpace ℝ (Fin d)) (R - c)) volume :=
          (measurableSet_ball.nullMeasurableSet)
        have hfin : volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R - c)) ≠ ⊤ :=
          (volume_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := R - c)).ne
        simpa [shell] using (MeasureTheory.measure_diff (μ := volume) hsub hnull hfin)

      have hshell_ratio_eq :
          volume shell / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)
            = ENNReal.ofReal (((R + c) ^ d - (R - c) ^ d) / R ^ d) := by
        rw [hshell_vol, hvol_ball (R + c), hvol_ball (R - c), hvol_ball R]
        -- factor K out of subtraction
        have hsubmul :
            ((ENNReal.ofReal (R + c)) ^ d - (ENNReal.ofReal (R - c)) ^ d) * K =
              (ENNReal.ofReal (R + c)) ^ d * K - (ENNReal.ofReal (R - c)) ^ d * K := by
          refine ENNReal.sub_mul (a := (ENNReal.ofReal (R + c)) ^ d)
            (b := (ENNReal.ofReal (R - c)) ^ d) (c := K) ?_
          intro _ _
          exact hK_ne_top
        rw [← hsubmul]
        rw [ENNReal.mul_div_mul_right
          (a := (ENNReal.ofReal (R + c)) ^ d - (ENNReal.ofReal (R - c)) ^ d)
          (b := (ENNReal.ofReal R) ^ d) (c := K) hK_ne_zero (by simpa using hK_ne_top)]
        -- rewrite powers
        have hpow1 : (ENNReal.ofReal (R + c)) ^ d = ENNReal.ofReal ((R + c) ^ d) :=
          (ENNReal.ofReal_pow (n := d) (by linarith [hR_nonneg, hc_nonneg])).symm
        have hpow2 : (ENNReal.ofReal (R - c)) ^ d = ENNReal.ofReal ((R - c) ^ d) :=
          (ENNReal.ofReal_pow (n := d) hRmc_nonneg).symm
        have hpowR : (ENNReal.ofReal R) ^ d = ENNReal.ofReal (R ^ d) :=
          (ENNReal.ofReal_pow (n := d) hR_nonneg).symm
        rw [hpow1, hpow2, hpowR]
        -- combine numerator using ofReal_sub
        have hnum :
            ENNReal.ofReal ((R + c) ^ d) - ENNReal.ofReal ((R - c) ^ d)
              = ENNReal.ofReal ((R + c) ^ d - (R - c) ^ d) := by
          simpa using
            (ENNReal.ofReal_sub ((R + c) ^ d) (q := (R - c) ^ d) (pow_nonneg hRmc_nonneg d)).symm
        rw [hnum]
        have hRpow_pos : 0 < R ^ d := pow_pos hRpos d
        simpa [div_eq_mul_inv] using
          (ENNReal.ofReal_div_of_pos (x := ((R + c) ^ d - (R - c) ^ d)) (y := R ^ d) hRpow_pos).symm

      have hnonneg : 0 ≤ ((R + c) ^ d - (R - c) ^ d) / R ^ d := by
        have hden : 0 < R ^ d := pow_pos hRpos d
        have hle : R - c ≤ R + c := by linarith
        have hpow_le : (R - c) ^ d ≤ (R + c) ^ d :=
          pow_le_pow_left₀ hRmc_nonneg hle d
        have hnum_nonneg : 0 ≤ (R + c) ^ d - (R - c) ^ d := by linarith
        exact div_nonneg hnum_nonneg (le_of_lt hden)

      rw [hshell_ratio_eq]
      have hlt :
          ENNReal.ofReal (((R + c) ^ d - (R - c) ^ d) / R ^ d) < ENNReal.ofReal (ε2.toReal) := by
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).2 hpow_ratio
      simpa [ENNReal.ofReal_toReal hε2ne_top] using hlt

    have hshell_ratio_le :
        volume shell / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) ≤ ε2 :=
      le_of_lt hshell_ratio_lt

    -- U subset ball 0 R
    have hU_subset_ball : U ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) R := by
      intro x hx
      simp [U] at hx
      rcases hx with ⟨n, hn, hx⟩
      exact hn hx

    have hvolU_le : volume U ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
      measure_mono hU_subset_ball

    -- inner ball covered by U (use ball_subset_union_hypercubes at radius R - c)
    have hinner : ball (0 : EuclideanSpace ℝ (Fin d)) (R - c) ⊆ U := by
      have h := ball_subset_union_hypercubes (d := d) (ℓ := ℓ) (R := R - c) hℓ
      have hR' : (R - c) + Real.sqrt d * ℓ = R := by
        simp [c]
      simpa [U, hR'] using h

    -- boundary region is in shell
    have hdiff_subset_shell : Set.diff (ball (0 : EuclideanSpace ℝ (Fin d)) R) U ⊆ shell := by
      intro x hx
      rcases hx with ⟨hxR, hxU⟩
      refine ⟨?_, ?_⟩
      ·
        have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆
            ball (0 : EuclideanSpace ℝ (Fin d)) (R + c) := by
          apply ball_subset_ball
          linarith
        exact hsub hxR
      ·
        intro hxInner
        apply hxU
        exact hinner hxInner

    have hvol_diff_le :
        volume (Set.diff (ball (0 : EuclideanSpace ℝ (Fin d)) R) U) ≤ volume shell :=
      measure_mono hdiff_subset_shell

    have hdiff_ratio_le :
        volume (Set.diff (ball (0 : EuclideanSpace ℝ (Fin d)) R) U)
            / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) ≤ ε2 := by
      have h1 :
          volume (Set.diff (ball (0 : EuclideanSpace ℝ (Fin d)) R) U)
              / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)
            ≤ volume shell / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
        ENNReal.div_le_div_right hvol_diff_le (volume (ball (0 : EuclideanSpace ℝ (Fin d)) R))
      exact le_trans h1 hshell_ratio_le

    -- finiteDensity R ≤ localDensity U + ε2
    have hballs_ball_le :
        volume (S.balls ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R)
          ≤ volume (S.balls ∩ U) + volume (Set.diff (ball (0 : EuclideanSpace ℝ (Fin d)) R) U) := by
      have hsubset :
          S.balls ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆
            (S.balls ∩ U) ∪ (Set.diff (ball (0 : EuclideanSpace ℝ (Fin d)) R) U) := by
        intro x hx
        rcases hx with ⟨hxBalls, hxBall⟩
        by_cases hxU : x ∈ U
        · exact Or.inl ⟨hxBalls, hxU⟩
        · exact Or.inr ⟨hxBall, hxU⟩
      have h1 :
          volume (S.balls ∩ ball (0 : EuclideanSpace ℝ (Fin d)) R)
            ≤ volume ((S.balls ∩ U) ∪ (Set.diff (ball (0 : EuclideanSpace ℝ (Fin d)) R) U)) :=
        measure_mono hsubset
      have h2 :
          volume ((S.balls ∩ U) ∪ (Set.diff (ball (0 : EuclideanSpace ℝ (Fin d)) R) U))
            ≤ volume (S.balls ∩ U) + volume (Set.diff (ball (0 : EuclideanSpace ℝ (Fin d)) R) U) :=
        MeasureTheory.measure_union_le (μ := volume) (S.balls ∩ U)
          (Set.diff (ball (0 : EuclideanSpace ℝ (Fin d)) R) U)
      exact le_trans h1 h2

    have hfd_le :
        S.finiteDensity R ≤
          volume (S.balls ∩ U) / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)
            +
            volume (Set.diff (ball (0 : EuclideanSpace ℝ (Fin d)) R) U)
                / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
      have hdiv :=
        ENNReal.div_le_div_right hballs_ball_le (volume (ball (0 : EuclideanSpace ℝ (Fin d)) R))
      simpa [SpherePacking.finiteDensity, div_eq_mul_inv, add_mul, add_assoc, add_comm,
        add_left_comm] using hdiv

    have hball_div_le_LD :
        volume (S.balls ∩ U) / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) ≤ S.localDensity U := by
      unfold SpherePacking.localDensity
      exact ENNReal.div_le_div_left hvolU_le (volume (S.balls ∩ U))

    have hsum_le :
        volume (S.balls ∩ U) / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)
            +
            volume (Set.diff (ball (0 : EuclideanSpace ℝ (Fin d)) R) U)
                / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)
          ≤ S.localDensity U + ε2 := by
      have h1 :
          volume (S.balls ∩ U) / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R)
            ≤ S.localDensity U := hball_div_le_LD
      have h2 :
          volume (Set.diff (ball (0 : EuclideanSpace ℝ (Fin d)) R) U)
              / volume (ball (0 : EuclideanSpace ℝ (Fin d)) R) ≤ ε2 := hdiff_ratio_le
      exact add_le_add h1 h2

    have hfd_le_LD : S.finiteDensity R ≤ S.localDensity U + ε2 :=
      le_trans hfd_le hsum_le

    have hLD_ge_fd : S.localDensity U ≥ S.finiteDensity R - ε2 := by
      have : S.finiteDensity R ≤ ε2 + S.localDensity U := by
        simpa [add_comm, add_left_comm, add_assoc] using hfd_le_LD
      exact (tsub_le_iff_left).2 this

    have hfin_ge : S.density - ε2 ≤ S.finiteDensity R := le_of_lt hfin_gt
    have hfin_ge' : (S.density - ε2) - ε2 ≤ S.finiteDensity R - ε2 :=
      tsub_le_tsub_right hfin_ge ε2

    have hLD_ge_density : S.localDensity U ≥ (S.density - ε2) - ε2 :=
      le_trans hfin_ge' hLD_ge_fd

    have hε2_add : ε2 + ε2 = ε := by
      simpa [ε2] using (ENNReal.add_halves ε)
    simpa [tsub_tsub, hε2_add] using hLD_ge_density

  -- apply pigeonhole on finite family of hypercubes
  have hcubes : (hypercubesInBall (d := d) ℓ R).Finite :=
    hypercubesInBall_finite (d := d) (ℓ := ℓ) (R := R) hℓ

  rcases exists_hypercube_high_density (d := d) S (ℓ := ℓ) (R := R) (Δ := S.density - ε)
      (by simpa [U] using hUdens) hΔpos hcubes hℓ with ⟨n, _hn, hnΔ⟩
  exact ⟨n, hnΔ⟩


open scoped ENNReal in
theorem localDensity_hypercube_le_periodicPackingFromHypercube_density_add {d : ℕ} (S : SpherePacking d) (hd : 0 < d)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (n : Fin d → ℤ)
    (hℓ_large : 4 * (S.separation / 2) < ℓ) :
    S.localDensity (hypercube (d := d) ℓ n)
      ≤ (periodicPackingFromHypercube (d := d) S ℓ hℓ n hd).density
        + volume (hypercube (d := d) ℓ n \ innerHypercube (d := d) ℓ (S.separation / 2) n)
            / volume (hypercube (d := d) ℓ n) := by
  classical
  -- abbreviations
  set cube : Set (EuclideanSpace ℝ (Fin d)) := hypercube (d := d) ℓ n
  set inner : Set (EuclideanSpace ℝ (Fin d)) :=
    innerHypercube (d := d) ℓ (S.separation / 2) n
  set P : PeriodicSpherePacking d := periodicPackingFromHypercube (d := d) S ℓ hℓ n hd
  have hr : 0 < (S.separation / 2 : ℝ) := half_pos S.separation_pos
  have hr' : 0 ≤ (S.separation / 2 : ℝ) := hr.le

  -- inner ⊆ cube
  have hinner_sub : inner ⊆ cube := by
    intro x hx
    simp only [inner, cube, innerHypercube, hypercube, Set.mem_setOf_eq] at hx ⊢
    intro i
    have hxi := hx i
    constructor
    · have : (n i : ℝ) * ℓ ≤ (n i : ℝ) * ℓ + 2 * (S.separation / 2) := by
        have : 0 ≤ 2 * (S.separation / 2 : ℝ) := by
          exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr'
        linarith
      exact le_trans this hxi.1
    · have : ((n i : ℝ) + 1) * ℓ - 2 * (S.separation / 2) ≤ ((n i : ℝ) + 1) * ℓ := by
        have : 0 ≤ 2 * (S.separation / 2 : ℝ) := by
          exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr'
        linarith
      exact lt_of_lt_of_le hxi.2 this

  -- volume (balls ∩ cube) ≤ volume (balls ∩ inner) + volume (cube \ inner)
  have hvol_decomp : volume (S.balls ∩ cube) ≤ volume (S.balls ∩ inner) + volume (cube \ inner) := by
    have h_union_le :
        volume ((S.balls ∩ inner) ∪ (S.balls ∩ (cube \ inner)))
          ≤ volume (S.balls ∩ inner) + volume (S.balls ∩ (cube \ inner)) :=
      MeasureTheory.measure_union_le (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (s := S.balls ∩ inner) (t := S.balls ∩ (cube \ inner))

    have h_union_eq : (S.balls ∩ inner) ∪ (S.balls ∩ (cube \ inner)) = S.balls ∩ cube := by
      ext x
      constructor
      · intro hx
        rcases hx with hx | hx
        · exact ⟨hx.1, hinner_sub hx.2⟩
        · exact ⟨hx.1, hx.2.1⟩
      · intro hx
        by_cases hxin : x ∈ inner
        · exact Or.inl ⟨hx.1, hxin⟩
        · exact Or.inr ⟨hx.1, ⟨hx.2, hxin⟩⟩

    have h1 : volume (S.balls ∩ cube) ≤ volume (S.balls ∩ inner) + volume (S.balls ∩ (cube \ inner)) := by
      have h := h_union_le
      rw [h_union_eq] at h
      exact h

    have h2 : volume (S.balls ∩ (cube \ inner)) ≤ volume (cube \ inner) := by
      exact measure_mono (Set.inter_subset_right)

    have h3 : volume (S.balls ∩ inner) + volume (S.balls ∩ (cube \ inner))
        ≤ volume (S.balls ∩ inner) + volume (cube \ inner) := by
      have h := add_le_add_left h2 (volume (S.balls ∩ inner))
      simpa [add_comm, add_left_comm, add_assoc] using h

    exact le_trans h1 h3

  -- Density on cube ≤ density on inner scaled + boundary ratio
  have hlocal_le :
      S.localDensity cube ≤
        S.localDensity inner * (volume inner / volume cube) + volume (cube \ inner) / volume cube := by
    -- unfold localDensity
    unfold SpherePacking.localDensity
    -- divide inequality
    have hdiv : volume (S.balls ∩ cube) / volume cube
        ≤ (volume (S.balls ∩ inner) + volume (cube \ inner)) / volume cube :=
      ENNReal.div_le_div_right hvol_decomp (volume cube)

    -- split the division over addition
    have hdiv_add : (volume (S.balls ∩ inner) + volume (cube \ inner)) / volume cube
        = volume (S.balls ∩ inner) / volume cube + volume (cube \ inner) / volume cube := by
      simpa using (ENNReal.add_div (a := volume (S.balls ∩ inner)) (b := volume (cube \ inner)) (c := volume cube))

    -- rewrite inner term
    have hinner_vol_pos : volume inner ≠ 0 :=
      (innerHypercube_volume_pos (d := d) (ℓ := ℓ) (r := S.separation / 2) hℓ_large hr hd n).ne'
    have hinner_vol_ne_top : volume inner ≠ ⊤ :=
      innerHypercube_volume_ne_top (d := d) (ℓ := ℓ) (r := S.separation / 2) hℓ_large hr.le n

    have hinner_term' :
        (volume (S.balls ∩ inner) / volume inner) * (volume inner / volume cube)
          = volume (S.balls ∩ inner) / volume cube := by
      calc
        (volume (S.balls ∩ inner) / volume inner) * (volume inner / volume cube)
            = volume (S.balls ∩ inner) * volume inner / (volume inner * volume cube) :=
              (ENNReal.mul_div_mul_comm (a := volume (S.balls ∩ inner)) (b := volume inner)
                (c := volume inner) (d := volume cube)
                (Or.inl hinner_vol_pos) (Or.inl hinner_vol_ne_top)).symm
        _ = volume inner * volume (S.balls ∩ inner) / (volume inner * volume cube) := by
              rw [mul_comm (volume (S.balls ∩ inner)) (volume inner)]
        _ = volume (S.balls ∩ inner) / volume cube :=
              ENNReal.mul_div_mul_left (a := volume (S.balls ∩ inner)) (b := volume cube)
                (c := volume inner) hinner_vol_pos hinner_vol_ne_top

    have hinner_term : volume (S.balls ∩ inner) / volume cube =
        (volume (S.balls ∩ inner) / volume inner) * (volume inner / volume cube) :=
      hinner_term'.symm

    -- assemble
    calc
      volume (S.balls ∩ cube) / volume cube
          ≤ (volume (S.balls ∩ inner) + volume (cube \ inner)) / volume cube := hdiv
      _ = volume (S.balls ∩ inner) / volume cube + volume (cube \ inner) / volume cube := hdiv_add
      _ = (volume (S.balls ∩ inner) / volume inner) * (volume inner / volume cube)
            + volume (cube \ inner) / volume cube := by
            -- rewrite the first summand
            rw [hinner_term]

  -- Bound inner term by periodic packing density
  have hinner_le_P : S.localDensity inner * (volume inner / volume cube) ≤ P.density := by
    simpa [P, inner, cube] using
      (periodicPackingFromHypercube_density_ge_localDensity_inner (d := d) (S := S)
        (ℓ := ℓ) (hℓ := hℓ) (n := n) (hd := hd) hℓ_large)

  have hsum : S.localDensity inner * (volume inner / volume cube) + volume (cube \ inner) / volume cube
      ≤ P.density + volume (cube \ inner) / volume cube := by
    have h := add_le_add_right hinner_le_P (volume (cube \ inner) / volume cube)
    simpa [add_comm, add_left_comm, add_assoc] using h

  have hfinal : S.localDensity cube ≤ P.density + volume (cube \ inner) / volume cube :=
    le_trans hlocal_le hsum

  -- unfold abbreviations in the goal and finish
  dsimp [cube, inner, P] at hfinal
  exact hfinal

open scoped ENNReal in
theorem volume_innerHypercube_eq_ofReal {d : ℕ} {ℓ r : ℝ} (hℓ : 4 * r < ℓ) (n : Fin d → ℤ) :
    volume (innerHypercube (d := d) ℓ r n) = ENNReal.ofReal ((ℓ - 4 * r) ^ d) := by
  classical
  -- Work in the function space via the measurable equivalence `EuclideanSpace.measurableEquiv`.
  set S : Set (Fin d → ℝ) :=
      Set.pi Set.univ
        (fun i : Fin d => Set.Ico ((n i : ℝ) * ℓ + 2 * r) (((n i : ℝ) + 1) * ℓ - 2 * r)) with hS
  have hpre : innerHypercube (d := d) ℓ r n = (EuclideanSpace.measurableEquiv (Fin d)) ⁻¹' S := by
    ext x
    -- `EuclideanSpace.measurableEquiv` is the identity on coordinates.
    simp [hS, innerHypercube, EuclideanSpace.coe_measurableEquiv, Set.mem_Ico]

  have hmp : MeasurePreserving (EuclideanSpace.measurableEquiv (Fin d)) :=
    EuclideanSpace.volume_preserving_measurableEquiv (ι := Fin d)

  calc
    volume (innerHypercube (d := d) ℓ r n) = volume ((EuclideanSpace.measurableEquiv (Fin d)) ⁻¹' S) := by
      simpa [hpre]
    _ = volume S := by
      simpa using
        (MeasureTheory.MeasurePreserving.measure_preimage_equiv
          (μa := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (μb := (volume : Measure (Fin d → ℝ))) hmp S)
    _ = ∏ i : Fin d, ENNReal.ofReal
        ((((n i : ℝ) + 1) * ℓ - 2 * r) - ((n i : ℝ) * ℓ + 2 * r)) := by
      -- compute volume in the function space
      simpa [hS] using
        (Real.volume_pi_Ico
          (a := fun i : Fin d => (n i : ℝ) * ℓ + 2 * r)
          (b := fun i : Fin d => ((n i : ℝ) + 1) * ℓ - 2 * r))
    _ = ENNReal.ofReal ((ℓ - 4 * r) ^ d) := by
      have hdiff : ∀ i : Fin d,
          (((n i : ℝ) + 1) * ℓ - 2 * r) - ((n i : ℝ) * ℓ + 2 * r) = ℓ - 4 * r := by
        intro i
        ring
      have hnonneg : 0 ≤ ℓ - 4 * r := by linarith
      -- simplify the product and convert to `ofReal ((ℓ - 4r) ^ d)`
      simp [hdiff, Fin.prod_const, ENNReal.ofReal_pow hnonneg]

open scoped ENNReal in
theorem hypercube_diff_inner_div_hypercube_lt {d : ℕ} (hd : 0 < d) {ℓ r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ' : δ < 1)
    (hℓ : 4 * r < ℓ) (h_ratio : 1 - δ < ((ℓ - 4 * r) / ℓ) ^ d) (n : Fin d → ℤ) :
    volume (hypercube (d := d) ℓ n \ innerHypercube (d := d) ℓ r n) / volume (hypercube (d := d) ℓ n)
      < ENNReal.ofReal δ := by
  classical
  have hℓpos : 0 < ℓ := by
    linarith
  have hℓpow_pos : 0 < ℓ ^ d := by
    simpa using pow_pos hℓpos d
  have hsub_nonneg : 0 ≤ (ℓ - 4 * r) ^ d := by
    have hbase : 0 ≤ ℓ - 4 * r := by
      exact le_of_lt (sub_pos.mpr hℓ)
    exact pow_nonneg hbase d

  -- Rewrite the volume of the difference using the standard measure-difference formula.
  rw [volume_hypercube_diff_inner (d := d) (ℓ := ℓ) (r := r) hℓ hr hd n]

  -- Rewrite volumes of the cube and inner cube using the explicit formulas.
  rw [volume_hypercube_eq_ofReal (d := d) (ℓ := ℓ) hℓpos n]
  rw [volume_innerHypercube_eq_ofReal (d := d) (ℓ := ℓ) (r := r) hℓ n]

  -- Convert the ENNReal subtraction of `ofReal`s into `ofReal` of a real subtraction.
  have hsub : ENNReal.ofReal (ℓ ^ d) - ENNReal.ofReal ((ℓ - 4 * r) ^ d) =
      ENNReal.ofReal (ℓ ^ d - (ℓ - 4 * r) ^ d) := by
    simpa using
      (ENNReal.ofReal_sub (p := ℓ ^ d) (q := (ℓ - 4 * r) ^ d) hsub_nonneg).symm
  rw [hsub]

  -- Move division inside `ofReal`.
  rw [← ENNReal.ofReal_div_of_pos (x := ℓ ^ d - (ℓ - 4 * r) ^ d) (y := ℓ ^ d) hℓpow_pos]

  -- Reduce to a real inequality.
  refine (ENNReal.ofReal_lt_ofReal_iff hδ).2 ?_

  -- Compute the real quotient and compare to `δ` using the hypothesis `h_ratio`.
  have hℓpow_ne : (ℓ ^ d) ≠ 0 := hℓpow_pos.ne'
  have hcalc : (ℓ ^ d - (ℓ - 4 * r) ^ d) / (ℓ ^ d) = 1 - ((ℓ - 4 * r) / ℓ) ^ d := by
    calc
      (ℓ ^ d - (ℓ - 4 * r) ^ d) / (ℓ ^ d)
          = (ℓ ^ d) / (ℓ ^ d) - (ℓ - 4 * r) ^ d / (ℓ ^ d) := by
              simpa [sub_div]
      _ = 1 - (ℓ - 4 * r) ^ d / (ℓ ^ d) := by
              simp [hℓpow_ne]
      _ = 1 - ((ℓ - 4 * r) / ℓ) ^ d := by
              -- `(a^d)/(b^d) = (a/b)^d`
              rw [show (ℓ - 4 * r) ^ d / (ℓ ^ d) = ((ℓ - 4 * r) / ℓ) ^ d by
                simpa using (div_pow (ℓ - 4 * r) ℓ d).symm]

  -- Rearrange the assumption `h_ratio`.
  have hineq : 1 - ((ℓ - 4 * r) / ℓ) ^ d < δ := by
    linarith [h_ratio]

  -- Conclude.
  simpa [hcalc] using hineq

open scoped ENNReal in
theorem exists_periodic_packing_density_approx {d : ℕ} (S : SpherePacking d) (hd : 0 < d) (ε : ENNReal)
    (hε : 0 < ε) (hε' : ε ≠ ⊤) :
    ∃ P : PeriodicSpherePacking d, S.density ≤ P.density + ε := by
  classical
  by_cases hSε : S.density ≤ ε
  · -- Trivial case: density already within ε
    let P : PeriodicSpherePacking d :=
      periodicPackingFromHypercube (d := d) S 1 (by norm_num) (fun _ => (0 : ℤ)) hd
    refine ⟨P, ?_⟩
    calc
      S.density ≤ ε := hSε
      _ ≤ P.density + ε := by
        simpa using (le_add_of_nonneg_left (zero_le P.density))
  · -- Nontrivial case: ε < S.density
    have hεS : ε < S.density := lt_of_not_ge hSε
    have hS_le_one : S.density ≤ 1 := SpherePacking.density_le_one (S := S)
    have hε_lt_one : ε < 1 := lt_of_lt_of_le hεS hS_le_one

    -- Set δ = ε / 2
    set δ : ENNReal := ε / 2 with hδ_def
    have hδ_pos : 0 < δ := by
      simpa [hδ_def] using
        (ENNReal.div_pos (ne_of_gt hε) (by simp : (2 : ENNReal) ≠ ⊤))
    have hδ_ne_top : δ ≠ ⊤ := by
      simpa [hδ_def] using (ENNReal.div_ne_top hε' (by norm_num))
    have hδ_le_ε : δ ≤ ε := by
      simpa [hδ_def] using (ENNReal.half_le_self (a := ε))
    have hδ_lt_density : δ < S.density := lt_of_le_of_lt hδ_le_ε hεS
    have hδ_le_density : δ ≤ S.density := le_of_lt hδ_lt_density

    -- Real version δR = δ.toReal
    set δR : ℝ := δ.toReal with hδR_def
    have hδR_pos : 0 < δR := by
      have hδ_lt_top : δ < ⊤ := lt_top_iff_ne_top.mpr hδ_ne_top
      have : 0 < δ.toReal := (ENNReal.toReal_pos_iff).2 ⟨hδ_pos, hδ_lt_top⟩
      simpa [hδR_def] using this
    have hδ_lt_one : δ < 1 := lt_of_le_of_lt hδ_le_ε hε_lt_one
    have hδR_lt_one : δR < 1 := by
      have : δ.toReal < (1 : ENNReal).toReal :=
        (ENNReal.toReal_lt_toReal hδ_ne_top (by simp)).2 hδ_lt_one
      simpa [hδR_def] using this

    -- Choose ℓ large so that inner volume ratio is > 1 - δR
    have hr : 0 < (S.separation / 2) := half_pos S.separation_pos
    obtain ⟨ℓ₀, hℓ₀_pos, hℓ₀_spec⟩ :=
      exists_ell_inner_volume_ratio_close_to_one (d := d) (r := S.separation / 2) (δ := δR)
        hr hδR_pos hd
    let ℓ : ℝ := ℓ₀ + 1
    have hℓ : 0 < ℓ := by linarith [hℓ₀_pos]
    have hℓ_gt : ℓ₀ < ℓ := by linarith
    have hℓ_large : 4 * (S.separation / 2) < ℓ := (hℓ₀_spec ℓ hℓ_gt).1
    have h_ratio : 1 - δR < ((ℓ - 4 * (S.separation / 2)) / ℓ) ^ d := (hℓ₀_spec ℓ hℓ_gt).2

    -- Pick a hypercube with large local density
    obtain ⟨n, hn⟩ :=
      exists_hypercube_localDensity_ge_density_sub (d := d) S hd (ℓ := ℓ) hℓ
        (ε := δ) hδ_pos hδ_ne_top hδ_lt_density

    -- Let P be the periodic packing induced by this hypercube
    let P : PeriodicSpherePacking d := periodicPackingFromHypercube (d := d) S ℓ hℓ n hd

    -- Boundary ratio
    let B : ENNReal :=
      volume (hypercube (d := d) ℓ n \ innerHypercube (d := d) ℓ (S.separation / 2) n)
        / volume (hypercube (d := d) ℓ n)

    refine ⟨P, ?_⟩

    -- Upper bound local density by periodic density plus boundary ratio
    have hlocal_le :
        S.localDensity (hypercube (d := d) ℓ n) ≤ P.density + B := by
      -- unfold B
      simpa [P, B, add_assoc] using
        (localDensity_hypercube_le_periodicPackingFromHypercube_density_add (d := d) S hd
          (ℓ := ℓ) hℓ n hℓ_large)

    -- Boundary ratio < δ
    have hboundary_lt : B < ENNReal.ofReal δR := by
      simpa [B] using
        (hypercube_diff_inner_div_hypercube_lt (d := d) hd (ℓ := ℓ) (r := S.separation / 2)
          (δ := δR) hr hδR_pos hδR_lt_one hℓ_large h_ratio n)
    have hboundary_lt' : B < δ := by
      have : ENNReal.ofReal δR = δ := by
        simpa [hδR_def] using (ENNReal.ofReal_toReal hδ_ne_top)
      simpa [this] using hboundary_lt
    have hboundary_le : B ≤ δ := le_of_lt hboundary_lt'

    -- Combine lower and upper bounds on local density
    have h_density_sub_le : S.density - δ ≤ P.density + B :=
      le_trans hn hlocal_le

    -- Add δ to both sides, then cancel
    have hcancel : S.density - δ + δ = S.density := tsub_add_cancel_of_le hδ_le_density
    have hmain1 : S.density ≤ P.density + B + δ := by
      have h' : S.density - δ + δ ≤ (P.density + B) + δ :=
        add_le_add_left h_density_sub_le δ
      -- reassociate RHS and cancel LHS
      simpa [add_assoc, hcancel] using h'

    -- Replace B by δ
    have hmain2 : P.density + B + δ ≤ P.density + δ + δ := by
      have htmp0 : B + P.density ≤ δ + P.density := add_le_add_left hboundary_le P.density
      have htmp : P.density + B ≤ P.density + δ := by
        simpa [add_comm, add_left_comm, add_assoc] using htmp0
      have htmp' : (P.density + B) + δ ≤ (P.density + δ) + δ :=
        add_le_add_left htmp δ
      simpa [add_assoc] using htmp'

    have hδ_add : δ + δ = ε := by
      simpa [hδ_def, add_assoc] using (ENNReal.add_halves ε)

    -- Finish
    have : P.density + δ + δ = P.density + ε := by
      simpa [add_assoc, hδ_add]

    exact le_trans hmain1 (le_trans hmain2 (by simpa [this]))


/-! ### The Main Theorem -/

/-- Periodic packings form a subset of all packings, so the periodic constant is at most
the general constant. -/
lemma periodicConstant_le_constant :
    PeriodicSpherePackingConstant d ≤ SpherePackingConstant d := by
  rw [PeriodicSpherePackingConstant, SpherePackingConstant]
  apply iSup_le
  intro P
  exact le_iSup SpherePacking.density P.toSpherePacking

/-- For any ε > 0, every packing's density is within ε of some periodic packing's density.
This shows the general constant is at most the periodic constant. -/
lemma constant_le_periodicConstant (hd : 0 < d) :
    SpherePackingConstant d ≤ PeriodicSpherePackingConstant d := by
  rw [SpherePackingConstant, PeriodicSpherePackingConstant]
  apply iSup_le
  intro S
  -- For each packing S, we need S.density ≤ ⨆ P, P.density
  -- We show this by approximation: for any ε > 0, there exists P with S.density ≤ P.density + ε
  -- The key insight is that `exists_periodic_packing_density_approx` gives us, for each ε > 0,
  -- a periodic packing P with S.density ≤ P.density + ε ≤ (⨆ P, P.density) + ε.
  -- Since this holds for all ε > 0, we have S.density ≤ ⨆ P, P.density.
  by_cases hS : S.density = ⊤
  · -- If S.density = ⊤, then some periodic packing must also have density ⊤
    -- (by the approximation lemma with arbitrarily small ε)
    -- For any finite M, there exists a periodic packing P with P.density ≥ M
    -- This is because S.density = ⊤ and S.density ≤ P.density + ε for some P
    -- means P.density ≥ S.density - ε = ⊤ - ε, and for small enough ε, this is arbitrarily large
    -- Actually, we need to be more careful: S.density ≤ P.density + ε with S.density = ⊤
    -- means P.density + ε = ⊤, so P.density = ⊤ (since ε < ⊤)
    -- Therefore ⨆ P, P.density = ⊤ = S.density
    rw [hS]
    have hone : (0 : ℝ≥0∞) < 1 := by norm_num
    obtain ⟨P, hP⟩ := exists_periodic_packing_density_approx S hd 1 hone ENNReal.one_ne_top
    have : P.density = ⊤ := by
      by_contra h
      have hPfin : P.density ≠ ⊤ := h
      -- hP : S.density ≤ P.density + 1, with S.density = ⊤
      rw [hS] at hP
      -- hP : ⊤ ≤ P.density + 1
      have htop : P.density + 1 = ⊤ := le_antisymm le_top hP
      have : P.density = ⊤ ∨ (1 : ℝ≥0∞) = ⊤ := ENNReal.add_eq_top.mp htop
      exact hPfin (this.resolve_right ENNReal.one_ne_top)
    calc ⊤ = P.density := this.symm
      _ ≤ ⨆ Q : PeriodicSpherePacking d, Q.density :=
          le_iSup (fun Q : PeriodicSpherePacking d => Q.density) P
  · -- For finite density, we use the approximation lemma
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hε' : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.mpr hε
    obtain ⟨P, hP⟩ := exists_periodic_packing_density_approx S hd ε hε' ENNReal.coe_ne_top
    calc S.density ≤ P.density + ε := hP
      _ ≤ (⨆ S : PeriodicSpherePacking d, S.density) + ε := by
        gcongr
        exact le_iSup_iff.mpr fun b a ↦ a P

/-- The periodic sphere packing constant equals the sphere packing constant. -/
theorem periodic_constant_eq_constant2 (hd : 0 < d) :
    PeriodicSpherePackingConstant d = SpherePackingConstant d :=
  le_antisymm periodicConstant_le_constant (constant_le_periodicConstant hd)
