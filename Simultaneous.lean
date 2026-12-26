/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Charges

open Finset UniqueFactorizationMonoid

namespace Simultaneous

/-- Slightly smaller binary constant away from the unit gap. -/
noncomputable def cutoff (K : ℕ) : ℝ := if K = 1 then 81 else 80.6

private theorem to_power {d : ℝ} {M : ℕ} {Y : ℝ} (hm : 0 < M) (hy : 0 < Y)
    (hu : bits M < d + Real.log Y / Real.log 2) : (M : ℝ) < 2^d * Y := by
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) hy.ne',Real.log_rpow (by norm_num)]
  unfold bits at hu
  apply (div_lt_div_iff_of_pos_right logtwo).mp
  rw [add_div,mul_div_cancel_right₀ _ logtwo.ne']
  exact hu

private theorem lift_log {a : ℝ} {M g J : ℕ} (hm : 0 < M) (hg : 0 < g) (hj : 0 < J)
    (hz : bits M < cutoff (g*J) + max (bits J) (a * bits (radical (g*J)))) :
    ((g*M : ℕ) : ℝ) < 2^(cutoff (g*J)) *
      max ((g*J : ℕ) : ℝ) ((g : ℝ) * ((radical (g*J) : ℕ) : ℝ)^a) := by
  let R : ℕ := radical (g*J)
  let Y : ℝ := max ((g*J : ℕ) : ℝ) ((g:ℝ)*(R : ℝ)^a)
  have hr : 0 < R := Nat.radical_pos _
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h₁ : bits g + bits J ≤ Real.log Y / Real.log 2 := by
    rw [← bits_mul hg hj]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (le_max_left _ _)) logtwo.le
  have h₂ : bits g + a*bits R ≤ Real.log Y / Real.log 2 := by
    have hu := Real.log_le_log (by positivity : 0 < (g:ℝ)*(R:ℝ)^a)
      (show (g:ℝ)*(R:ℝ)^a ≤ Y from le_max_right _ _)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity)] at hu
    unfold bits
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right hu logtwo.le
  have hc : bits g + max (bits J) (a*bits R) ≤ Real.log Y / Real.log 2 := by
    rw [add_max]
    exact max_le h₁ h₂
  apply to_power (Nat.mul_pos hg hm) hy
  rw [bits_mul hg hm]
  unfold R at hc
  linarith

private theorem lift_rad {a : ℝ} {g J : ℕ} (ha : 31.7 ≤ a) (hg : 0 < g) (hj : 0 < J)
    (h₂ : FullAt 2 g) :
    max ((g*J : ℕ) : ℝ) ((g : ℝ) * ((radical (g*J) : ℕ) : ℝ)^a) ≤ ((g*J : ℕ) : ℝ)^a := by
  have hK := Nat.mul_pos hg hj
  have hr := Nat.radical_pos (g*J)
  apply max_le
  · have hl : 1 ≤ ((g*J : ℕ) : ℝ) := by exact_mod_cast hK
    simpa using Real.rpow_le_rpow_of_exponent_le hl (by linarith : 1 ≤ a)
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity),
      Real.log_rpow (by positivity)]
    apply (div_le_div_iff_of_pos_right logtwo).mp
    rw [add_div,mul_div_assoc,mul_div_assoc]
    have h₀ : 0 ≤ bits g := div_nonneg
      (Real.log_nonneg (by exact_mod_cast hg : 1 ≤ (g:ℝ))) logtwo.le
    have he := factor_two hg hj h₂
    change bits g + a*bits (radical (g*J)) ≤ a*bits (g*J)
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2 ≤ a)
      (by linarith : 0 ≤ bits (g*J) - bits (radical (g*J)))]

theorem reduced_log {a : ℝ} {g A B J : ℕ} (ha : 31.7 ≤ a) (P : Spectral a)
    (hg : 0 < g) (hA : 0 < A) (hB : 0 < B) (hJ : 0 < J)
    (hc : A.Coprime B) (he : A = B+J ∨ B = A+J)
    (h₃ : FullAt 3 (g*A)) (h₂ : FullAt 2 (g*B)) :
    bits (max A B) < cutoff (g*J) + max (bits J) (a*bits (radical (g*J))) := by
  have hp := P hA hB hJ hc he
  obtain ⟨hl,hh⟩ := radius_control hg hA hB hJ h₃ h₂
  by_cases hk : g*J = 1
  · rw [cutoff,ite_eq_left hk]
    have ht : bits (radical (g*J)) = 0 := by rw [hk,bits_rad,Nat.primeFactors_one,sum_empty]
    rw [ht] at hl
    by_contra! h
    have hs := le_max_left (bits J) (a * bits (radical (g*J)))
    have hn := le_max_right (bits J) (a * bits (radical (g*J)))
    rw [ht] at hn h hs
    linarith [hp.B81 (by linarith)]
  · have hk' : 1 < g*J := lt_of_le_of_ne (Nat.mul_pos hg hJ) (Ne.symm hk)
    rw [cutoff,ite_eq_right hk]
    exact nonunit_log ha (bits_rad_ge hk') hl hh hp

/-- The gap exponent from Justin, Proposition 9, profile A. -/
noncomputable def exponent := (46:ℝ) / (3 - Real.sqrt (40-72*Real.sqrt (3/11)))

theorem exponent_bounds : 31.7 ≤ exponent ∧ exponent < 31.702 := by
  let t := Real.sqrt (3/11)
  have ht : t^2 = 3/11 := Real.sq_sqrt (by norm_num)
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have hl : 0.52223296 ≤ t := by nlinarith
  have hu : t ≤ 0.52223298 := by nlinarith
  let u := Real.sqrt (40-72*t)
  have hu₂ : u^2 = 40-72*t := Real.sq_sqrt (by linarith)
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  have h₁ : 1.54894 ≤ u := by nlinarith
  have h₂ : u ≤ 1.54895 := by nlinarith
  have hd : 0 < 3-u := by linarith
  change 31.7 ≤ 46/(3-u) ∧ 46/(3-u) < 31.702
  rw [le_div_iff₀ hd,div_lt_iff₀ hd]
  constructor <;> linarith

/-- The uniform estimate, including the radical refinement and both signs.
    It assumes exactly the displayed spectral comparison family. -/
theorem simultaneous (P : Spectral exponent) {U V K : ℕ} (hU : 0 < U) (hV : 0 < V)
    (hK : 0 < K) (he : U = V+K ∨ V = U+K) (h₃ : FullAt 3 U) (h₂ : FullAt 2 V) :
    let g := U.gcd V
    let R : ℝ := (radical K : ℕ)
    let X : ℝ := (max U V : ℕ)
    X < 2^(cutoff K) * max (K : ℝ) ((g:ℝ) * R^exponent) ∧
    2^(cutoff K) * max (K : ℝ) ((g:ℝ) * R^exponent) ≤ 2^(cutoff K) * (K:ℝ)^exponent := by
  let g := U.gcd V
  have hg : 0 < g := Nat.gcd_pos_of_pos_left V hU
  have hgU : g ∣ U := Nat.gcd_dvd_left _ _
  have hgV : g ∣ V := Nat.gcd_dvd_right _ _
  have hgK : g ∣ K := by
    rcases he with he|he
    · exact (Nat.dvd_add_iff_right hgV).mpr (he ▸ hgU)
    · exact (Nat.dvd_add_iff_right hgU).mpr (he ▸ hgV)
  let A := U/g
  let B := V/g
  let J := K/g
  have ha : 0 < A := Nat.div_pos (Nat.le_of_dvd hU hgU) hg
  have hb : 0 < B := Nat.div_pos (Nat.le_of_dvd hV hgV) hg
  have hj : 0 < J := Nat.div_pos (Nat.le_of_dvd hK hgK) hg
  have hA : g*A = U := Nat.mul_div_cancel' hgU
  have hB : g*B = V := Nat.mul_div_cancel' hgV
  have hJ : g*J = K := Nat.mul_div_cancel' hgK
  have hX : g*max A B = max U V := by rw [← Nat.mul_max_mul_left,hA,hB]
  have hc : A.Coprime B := Nat.coprime_div_gcd_div_gcd hg
  have he' : A = B+J ∨ B = A+J := by
    rcases he with hh|hh
    · left
      apply Nat.eq_of_mul_eq_mul_left hg
      rw [mul_add,hA,hB,hJ,hh]
    · right
      apply Nat.eq_of_mul_eq_mul_left hg
      rw [mul_add,hA,hB,hJ,hh]
  have hgg : FullAt 2 g := by
    intro p hp hd
    exact Nat.dvd_gcd ((pow_dvd_pow p (by decide : 2 ≤ 3)).trans (h₃ p hp (hd.trans hgU)))
      (h₂ p hp (hd.trans hgV))
  have hs := reduced_log exponent_bounds.1 P hg ha hb hj hc he'
    (by rw [hA]; exact h₃) (by rw [hB]; exact h₂)
  have hres := lift_log (ha.trans_le (le_max_left A B)) hg hj hs
  have hrad := lift_rad exponent_bounds.1 hg hj hgg
  rw [hX,hJ] at hres
  rw [hJ] at hrad
  exact ⟨hres,mul_le_mul_of_nonneg_left hrad (by positivity)⟩

/-- Additional weighted form when no gap valuation after reduction exceeds twelve. -/
theorem weighted (P : Spectral exponent) {A B J : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hj : 0 < J) (hc : A.Coprime B) (he : A = B+J ∨ B = A+J)
    (hmax : ∀ p, J.factorization p ≤ 12) :
    ((max A B : ℕ) : ℝ) < 2^(81 + exponent * weight A B J) := by
  obtain ⟨ho,hu⟩ := weight_control ha hb hj hmax
  have hm := ha.trans_le (le_max_left A B)
  have hl := weighted_log exponent_bounds.1 ho hu (P ha hb hj hc he)
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by norm_num)]
  exact (div_lt_iff₀ logtwo).mp hl

#print axioms exponent_bounds
#print axioms simultaneous
#print axioms weighted

end Simultaneous
