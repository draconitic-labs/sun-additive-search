module

public import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

/-! # Arbitrarily large sums of reciprocals in the class 3 mod 4 -/

public section
namespace Isolated

open Filter Finset
open scoped Topology
noncomputable section

private def Q (n : ℕ) :=
  (Ioc 0 (4^n)).filter fun p : ℕ => p.Prime ∧ p ≡ 3 [MOD 4]

private lemma lower : ∀ᶠ n : ℕ in atTop,
    1/4 ≤ ((Q n).card : ℝ) * (n*Real.log 4) / 4^n := by
  have h := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (by decide : Nat.Coprime 3 4)
  have t : Tendsto (fun n : ℕ => (((4:ℕ)^n:ℕ):ℝ)) atTop atTop := by
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have k := (h.comp t).eventually
    (le_mem_nhds (show (1:ℝ)/4 < (Nat.totient 4:ℝ)⁻¹ by norm_num [show Nat.totient 4 = 2 by decide]))
  simp only [Function.comp_apply, Nat.floor_natCast] at k
  simpa only [Q, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow] using k

private lemma increasing {m n : ℕ} (h : m ≤ n) : Q m ⊆ Q n := by
  intro p hp
  obtain ⟨hp,hq⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1,
    (mem_Ioc.mp hp).2.trans (Nat.pow_le_pow_right (by decide) h)⟩,hq⟩

private def W (n : ℕ) := ∑ q ∈ Q n, (1:ℝ)/q
private def E (n : ℕ) := W n - (Q n).card / (4:ℝ)^n

private lemma compare (m n : ℕ) (h : m ≤ n) :
    W m - (Q m).card / (4:ℝ)^n ≤ E n := by
  have hn (q : ℕ) (hq : q ∈ Q n) : 0 ≤ (1:ℝ)/q - 1/4^n := by
    obtain ⟨l,u⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by exact_mod_cast l) (by exact_mod_cast u)
  have g := sum_le_sum_of_subset_of_nonneg (increasing h) (f := fun q : ℕ => (1:ℝ)/q - 1/4^n)
    (fun q hq _ => hn q hq)
  simpa [E,W,sum_sub_distrib,div_eq_mul_inv] using g

private def H (n : ℕ) := ∑ i ∈ range n, (1:ℝ)/(i+1)

private lemma divergent : Tendsto W atTop atTop := by
  obtain ⟨m,h⟩ := eventually_atTop.mp lower
  have log : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have c : 0 < 8 * Real.log 4 := by positivity
  have bound (n : ℕ) (hn : m ≤ n) :
      H n ≤ H m + 8 * Real.log 4 * (E n - E m) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have g := compare n (n+1) (by omega)
      have l : 1/4 ≤ n * (Real.log 4 * ((Q n).card / (4:ℝ)^n)) := by
        convert h n hn using 1
        ring
      have v : 0 ≤ Real.log 4 * ((Q n).card / (4:ℝ)^n) := by positivity
      have step : (1:ℝ)/(n+1) ≤ 8 * Real.log 4 * (E (n+1)-E n) := by
        have w : (3:ℝ)/4 * ((Q n).card / (4:ℝ)^n) ≤ E (n+1)-E n := by
          rw [pow_succ] at g
          unfold E at *
          linarith [show ((Q n).card:ℝ) / (4^n * 4) = ((Q n).card / (4:ℝ)^n) / 4 by ring]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left w c.le)
        apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
        linarith
      have recu : H (n+1) = H n + (1:ℝ)/(n+1) := sum_range_succ _ _
      rw [recu]
      linarith
  have t : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop m,
    t.eventually (eventually_ge_atTop (H m + 8*Real.log 4*(b-E m)))] with n hn hi
  have a : b ≤ E n := by
    apply le_of_mul_le_mul_left _ c
    linarith [bound n hn]
  exact a.trans (sub_le_self _ (by positivity))

theorem many_primes (T : ℕ) (R : ℝ) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q%4=3 ∧ T < q) ∧
      R < ∑ q ∈ S, (1:ℝ)/q := by
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop T).and
    (divergent.eventually (eventually_gt_atTop (R+W T)))).exists
  refine ⟨Q n \ Q T,?_,?_⟩
  · intro q hq
    obtain ⟨a,b⟩ := mem_sdiff.mp hq
    obtain ⟨l,p,c⟩ := mem_filter.mp a
    refine ⟨p,c,?_⟩
    by_contra! e
    have z : T < 4^T := Nat.lt_pow_self (by decide)
    exact b (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp l).1,by omega⟩,p,c⟩)
  have e := sum_sdiff (increasing hn) (f:=fun q : ℕ => (1:ℝ)/q)
  unfold W at h
  linarith

end
end Isolated
