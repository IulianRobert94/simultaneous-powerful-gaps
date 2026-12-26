/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Envelope

open Finset UniqueFactorizationMonoid

namespace Simultaneous

noncomputable def bits (N : ℕ) : ℝ := Real.log N / Real.log 2

def FullAt (r N : ℕ) := ∀ p : ℕ, p.Prime → p ∣ N → p^r ∣ N

/-- Prime costs at a reduced gap J, for the cube-full side A and the powerful side B.
    The gap is checked first. In the primitive setting the three supports are disjoint. -/
def cost (A B J p : ℕ) : ℕ :=
  if 0 < J.factorization p then (12-J.factorization p) + (36-J.factorization p)
  else if 0 < A.factorization p then 16*(3-A.factorization p)
  else if 0 < B.factorization p then 24*(2-B.factorization p)
  else 0

noncomputable def weight (A B J : ℕ) : ℝ :=
  (∑ p ∈ (A*B*J).primeFactors, (cost A B J p : ℝ) * bits p) / 46

/-- Analytic hypothesis, retained throughout. -/
def Spectral (a : ℝ) : Prop :=
  ∀ {A B J : ℕ}, 0 < A → 0 < B → 0 < J → A.Coprime B →
    A = B+J ∨ B = A+J →
    Comparisons (bits (max A B)) (bits J) a (weight A B J)

theorem logtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem bits_prime {p : ℕ} (hp : p.Prime) : 1 ≤ bits p := by
  apply (le_div_iff₀ logtwo).mpr
  rw [one_mul]
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)

theorem bits_prime_nonneg {n p : ℕ} (hp : p ∈ n.primeFactors) : 0 ≤ bits p :=
  zero_le_one.trans (bits_prime (Nat.mem_primeFactors.mp hp).1)

theorem bits_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    bits (m*n) = bits m + bits n := by
  unfold bits
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]

theorem bits_prod {s : Finset ℕ} {f : ℕ → ℕ} (h : ∀ p ∈ s, 0 < f p) :
    bits (∏ p ∈ s, f p) = ∑ p ∈ s, bits (f p) := by
  unfold bits
  rw [Nat.cast_prod,Real.log_prod (fun p hp => by have := h p hp; positivity),div_eq_mul_inv,
    Finset.sum_mul]
  simp only [div_eq_mul_inv]

theorem bits_rad (K : ℕ) : bits (radical K) = ∑ p ∈ K.primeFactors, bits p := by
  rw [Nat.radical_eq_prod_primeFactors]
  exact bits_prod (fun _ hp => (Nat.mem_primeFactors.mp hp).1.pos)

theorem bits_expand {N K : ℕ} (hn : 0 < N) (hk : 0 < K) (hd : N ∣ K) :
    bits N = ∑ p ∈ K.primeFactors, (N.factorization p : ℝ) * bits p := by
  refine Eq.trans ?_ (Finset.sum_subset (f:=fun p => (N.factorization p : ℝ) * bits p)
    (Nat.primeFactors_mono hd hk.ne') ?_)
  · calc
      bits N = bits (∏ p ∈ N.primeFactors, p ^ N.factorization p) :=
        congrArg bits (Nat.prod_primeFactors_pow_factorization hn.ne')
      _ = ∑ p ∈ N.primeFactors, bits (p ^ N.factorization p) :=
        bits_prod (fun _ hp => pow_pos (Nat.mem_primeFactors.mp hp).1.pos _)
      _ = _ := by
        apply sum_congr rfl
        intro p _
        unfold bits
        rw [Nat.cast_pow,Real.log_pow,mul_div_assoc]
  · intro p hp hx
    have hh : ¬ p ∣ N := fun h => hx
      (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,h,hn.ne'⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hh]

theorem bits_rad_ge {K : ℕ} (hk : 1 < K) : 1 ≤ bits (radical K) := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hk.ne'
  rw [bits_rad]
  exact (bits_prime hp).trans (single_le_sum (fun _ ht => bits_prime_nonneg ht)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))

theorem cost_bound (A B J p : ℕ) : cost A B J p ≤ 46 := by
  unfold cost
  split_ifs <;> omega

theorem cost_saving {A B J p : ℕ} (h : 4 ≤ J.factorization p) : cost A B J p ≤ 40 := by
  unfold cost
  split_ifs <;> omega

theorem weight_restrict {g A B J : ℕ} (hg : 0 < g) (ha : 0 < A) (hb : 0 < B)
    (hj : 0 < J) (h₃ : FullAt 3 (g*A)) (h₂ : FullAt 2 (g*B)) :
    46 * weight A B J = ∑ p ∈ (g*J).primeFactors, (cost A B J p : ℝ) * bits p := by
  let f : ℕ → ℝ := fun p => (cost A B J p : ℝ) * bits p
  let T := (A*B*J).primeFactors ∪ (g*J).primeFactors
  unfold weight
  rw [mul_div_cancel₀ _ (by norm_num : (46:ℝ) ≠ 0)]
  refine Eq.trans (b:=∑ p ∈ T, f p) (sum_subset subset_union_left ?_)
    (sum_subset subset_union_right ?_).symm
  · intro p hp hx
    have hpp := (Nat.mem_primeFactors.mp ((mem_union.mp hp).resolve_left hx)).1
    have hpn : ¬ p ∣ A*B*J := fun h => hx (Nat.mem_primeFactors.mpr ⟨hpp,h,by positivity⟩)
    have hpa : ¬ p ∣ A := fun h => hpn ((h.mul_right B).mul_right J)
    have hpb : ¬ p ∣ B := fun h => hpn ((h.mul_left A).mul_right J)
    have hpj : ¬ p ∣ J := fun h => hpn (h.mul_left (A*B))
    simp [cost,Nat.factorization_eq_zero_of_not_dvd hpa,
      Nat.factorization_eq_zero_of_not_dvd hpb,Nat.factorization_eq_zero_of_not_dvd hpj]
  · intro p hp hx
    have hpp := (Nat.mem_primeFactors.mp ((mem_union.mp hp).resolve_right hx)).1
    have hpn : ¬ p ∣ g*J := fun h => hx (Nat.mem_primeFactors.mpr ⟨hpp,h,by positivity⟩)
    have hpg : ¬ p ∣ g := fun h => hpn (h.mul_right J)
    have hpj : ¬ p ∣ J := fun h => hpn (h.mul_left g)
    have general {r N : ℕ} (hn : 0 < N) (hf : FullAt r (g*N))
        (ht : 0 < N.factorization p) : r ≤ N.factorization p := by
      have hd := (hpp.dvd_iff_one_le_factorization hn.ne').mpr ht
      have hv := (hpp.pow_dvd_iff_le_factorization (by positivity : g*N ≠ 0)).mp
        (hf p hpp (hd.mul_left g))
      rw [Nat.factorization_mul hg.ne' hn.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpg,zero_add] at hv
      exact hv
    have hC : cost A B J p = 0 := by
      unfold cost
      rw [Nat.factorization_eq_zero_of_not_dvd hpj]
      have hA := general ha h₃
      have hB := general hb h₂
      split_ifs <;> omega
    simp [f,hC]

theorem radius_control {g A B J : ℕ} (hg : 0 < g) (ha : 0 < A) (hb : 0 < B)
    (hj : 0 < J) (h₃ : FullAt 3 (g*A)) (h₂ : FullAt 2 (g*B)) :
    weight A B J ≤ bits (radical (g*J)) ∧
    (46 * (bits (radical (g*J)) - weight A B J) ≥ 6 ∨ bits J ≤ 3 * bits (radical (g*J))) := by
  let T := (g*J).primeFactors
  have he : 46 * (bits (radical (g*J)) - weight A B J) =
      ∑ p ∈ T, (46 - (cost A B J p : ℝ)) * bits p := by
    rw [mul_sub,bits_rad,weight_restrict hg ha hb hj h₃ h₂,Finset.mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have hh (p) (hp : p ∈ T) : 0 ≤ (46 - (cost A B J p : ℝ)) * bits p :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast cost_bound A B J p)) (bits_prime_nonneg hp)
  constructor
  · have := (Finset.sum_nonneg hh).trans he.ge
    linarith
  by_cases h : ∀ p ∈ T, J.factorization p ≤ 3
  · right
    rw [bits_expand hj (by positivity : 0 < g*J) (dvd_mul_left _ _),bits_rad,Finset.mul_sum]
    exact Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right
      (by exact_mod_cast h p hp) (bits_prime_nonneg hp))
  left
  push Not at h
  obtain ⟨p,hp,hlarge⟩ := h
  rw [he]
  refine le_trans ?_ (single_le_sum hh hp)
  have hc : (cost A B J p : ℝ) ≤ 40 := by exact_mod_cast cost_saving hlarge
  have hu := bits_prime (Nat.mem_primeFactors.mp hp).1
  nlinarith

theorem weight_control {A B J : ℕ} (ha : 0 < A) (hb : 0 < B) (hj : 0 < J)
    (hmax : ∀ p, J.factorization p ≤ 12) :
    (weight A B J = 0 ∨ 16 ≤ 46 * weight A B J) ∧ bits J ≤ 23 * weight A B J := by
  let T := (A*B*J).primeFactors
  have he : 46 * weight A B J = ∑ p ∈ T, (cost A B J p : ℝ) * bits p := by
    unfold weight
    rw [mul_div_cancel₀ _ (by norm_num : (46:ℝ) ≠ 0)]
  constructor
  · by_cases h : ∀ p ∈ T, cost A B J p = 0
    · left
      unfold weight
      rw [sum_eq_zero (fun p hp => by simp [h p hp]),zero_div]
    right
    push Not at h
    obtain ⟨p,hp,hn⟩ := h
    have hc : 16 ≤ cost A B J p := by
      have hh := hmax p
      unfold cost at hn ⊢
      split_ifs at * <;> omega
    rw [he]
    refine le_trans ?_ (single_le_sum (fun q hq =>
      mul_nonneg (Nat.cast_nonneg (cost A B J q)) (bits_prime_nonneg hq)) hp)
    have h₁ : (16 : ℝ) ≤ cost A B J p := by exact_mod_cast hc
    have h₂ := bits_prime (Nat.mem_primeFactors.mp hp).1
    nlinarith
  · have hx : 2 * bits J ≤ 46 * weight A B J := by
      rw [bits_expand hj (by positivity : 0 < A*B*J) (dvd_mul_left _ _),he,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have hc : 2 * J.factorization p ≤ cost A B J p := by
        have := hmax p
        unfold cost
        split_ifs <;> omega
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (bits_prime_nonneg hp)
    linarith

theorem factor_two {g J : ℕ} (hg : 0 < g) (hj : 0 < J)
    (h₂ : FullAt 2 g) : bits g ≤ 2 * (bits (g*J) - bits (radical (g*J))) := by
  have hK := Nat.mul_pos hg hj
  rw [bits_expand hg hK (dvd_mul_right _ _),bits_expand hK hK dvd_rfl,bits_rad,
    ← sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpp,hpd,hNZ⟩ := Nat.mem_primeFactors.mp hp
  have h₁ := (hpp.dvd_iff_one_le_factorization hNZ).mp hpd
  have he : g.factorization p + 2 ≤ 2 * (g*J).factorization p := by
    have hmul := Nat.factorization_mul hg.ne' hj.ne'
    have hgen : (g*J).factorization p = g.factorization p + J.factorization p := by
      rw [hmul,Finsupp.add_apply]
    by_cases h : 0 < g.factorization p
    · have hd := (hpp.dvd_iff_one_le_factorization hg.ne').mpr h
      have hv := (hpp.pow_dvd_iff_le_factorization hg.ne').mp (h₂ p hpp hd)
      omega
    · omega
  have he' : (g.factorization p : ℝ)+2 ≤ 2*((g*J).factorization p : ℝ) := by
    exact_mod_cast he
  nlinarith [mul_le_mul_of_nonneg_right he' (bits_prime_nonneg hp)]

#print axioms radius_control
#print axioms weight_control

end Simultaneous
