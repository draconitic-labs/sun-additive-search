module

public import Isolated.Primes
import Mathlib.Tactic

/-! # Prime averages of periodic indicators -/

public section
namespace Isolated

open Filter Finset
open scoped Topology
noncomputable section

@[expose] def avg (f : ℕ → ℝ) := fun x : ℝ =>
  (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, f p) * (Real.log x / x)

@[expose] def Mean (f : ℕ → ℝ) (y : ℝ) : Prop := Tendsto (avg f) atTop (𝓝 y)

namespace Mean

variable {f g : ℕ → ℝ} {a b : ℝ}

theorem sub (h : Mean f a) (k : Mean g b) :
    Mean (fun p => f p - g p) (a-b) := by
  unfold Mean avg at *
  simpa [sum_sub_distrib,sub_mul,Pi.sub_def] using h.sub k

theorem add (h : Mean f a) (k : Mean g b) :
    Mean (fun p => f p + g p) (a+b) := by
  unfold Mean avg at *
  simpa [sum_add_distrib,add_mul,Pi.add_def] using h.add k

theorem scale (h : Mean f a) (c : ℝ) :
    Mean (fun p => c * f p) (c*a) := by
  unfold Mean avg at *
  simpa [← mul_sum,mul_assoc] using h.const_mul c

theorem total {ι : Type} {F : ι → ℕ → ℝ} {l : ι → ℝ}
    (P : Finset ι) (h : ∀ i ∈ P, Mean (F i) (l i)) :
    Mean (fun p => ∑ i ∈ P, F i p) (∑ i ∈ P, l i) := by
  unfold Mean at *
  have k := tendsto_finsetSum P h
  refine k.congr (fun x => ?_)
  simp only [avg]
  rw [← sum_mul,sum_comm]

theorem one : Mean (fun _ => 1) 1 := by
  have h := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (by decide : Nat.Coprime 0 1)
  unfold Mean avg
  simpa [Nat.ModEq,Nat.mod_one,mul_div_assoc] using h

theorem ap {m a : ℕ} (hm : 0 < m) (ha : a.Coprime m) :
    Mean (fun p => if p ≡ a [MOD m] then 1 else 0) (1/Nat.totient m) := by
  have : NeZero m := ⟨hm.ne'⟩
  unfold Mean avg
  simpa [← sum_filter,filter_filter,mul_div_assoc] using
    Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha

end Mean

@[expose] def hit (s t m p : ℕ) : ℝ :=
  if p+s ≡ t [MOD m] then 1 else 0

private lemma shift {s t m : ℕ} (h : s+t < m) (p : ℕ) :
    p+s ≡ t [MOD m] ↔ p ≡ m+t-s [MOD m] := by
  have e : m+t-s+s ≡ t [MOD m] := by
    rw [show m+t-s+s=m+t by omega]
    simp [Nat.ModEq]
  exact ⟨fun k => Nat.ModEq.add_right_cancel' s (k.trans e.symm),
    fun k => (k.add_right s).trans e⟩

private lemma prime_shift {s t q m : ℕ}
    (ne : s ≠ t) (hq : q.Prime) (lt : s+t < q) (d : q ∣ m) (hm : 0 < m) :
    (m+t-s).Coprime q := by
  apply Nat.Coprime.symm
  rw [hq.coprime_iff_not_dvd]
  intro bad
  have low := Nat.le_of_dvd hm d
  have u := congrArg (· % q) (show m+t-s+s=m+t by omega)
  exact ne (by simpa [Nat.add_mod, Nat.mod_eq_zero_of_dvd d, Nat.mod_eq_zero_of_dvd bad,
    Nat.mod_eq_of_lt (show s < q by omega),Nat.mod_eq_of_lt (show t < q by omega)] using u)

private lemma mean_shift {s t m : ℕ} (h : s+t < m) (c : (m+t-s).Coprime m) :
    Mean (hit s t m) (1/Nat.totient m) := by
  have e : hit s t m = fun p => if p ≡ m+t-s [MOD m] then (1:ℝ) else 0 := by
    ext
    simp [hit,shift h]
  rw [e]
  exact Mean.ap (by omega) c

variable {s t q r : ℕ}

theorem hit_prime (ne : s ≠ t) (hq : q.Prime) (lt : s+t < q) :
    Mean (hit s t q) (1/((q:ℝ)-1)) := by
  simpa [Nat.totient_prime hq,Nat.cast_sub hq.one_lt.le] using
    mean_shift lt (prime_shift ne hq lt dvd_rfl hq.pos)

theorem hit_square (ne : s ≠ t) (hq : q.Prime) (lt : s+t < q) :
    Mean (hit s t (q^2)) (1/q * (1/((q:ℝ)-1))) := by
  have g : s+t < q^2 := lt.trans_le (by nlinarith [hq.two_le])
  have u : q ∣ q^2 := by simp [sq]
  have w := mean_shift g ((prime_shift ne hq lt u (by omega)).pow_right 2)
  rw [Nat.totient_prime_pow_succ hq 1] at w
  simpa [Nat.cast_sub hq.one_lt.le,div_eq_mul_inv,mul_comm] using w

theorem hit_cross (ne : s ≠ t) (hq : q.Prime) (hr : r.Prime)
    (lt : s+t < q) (lr : s+t < r) (nqr : q ≠ r) :
    Mean (fun p => hit s t q p * hit s t r p) (1/((q:ℝ)-1) * (1/((r:ℝ)-1))) := by
  have c : q.Coprime r := (Nat.coprime_primes hq hr).mpr nqr
  have z := Nat.mul_pos hq.pos hr.pos
  have g : s+t < q*r := lt.trans_le (Nat.le_mul_of_pos_right _ hr.pos)
  have u := mean_shift g ((prime_shift ne hq lt (dvd_mul_right q r) z).mul_right
    (prime_shift ne hr lr (dvd_mul_left r q) z))
  have e : (fun p => hit s t q p * hit s t r p) = hit s t (q*r) := by
    ext p
    simp only [hit,← Nat.modEq_and_modEq_iff_modEq_mul c]
    split_ifs <;> simp_all
  rw [e]
  rw [Nat.totient_mul c,Nat.totient_prime hq,Nat.totient_prime hr] at u
  simpa [Nat.cast_sub hq.one_lt.le,Nat.cast_sub hr.one_lt.le,div_eq_mul_inv,mul_comm] using u

end
end Isolated
