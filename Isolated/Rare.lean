module

public import Isolated.Variance
import Mathlib.Tactic

/-! # Fixed nonzero translates of primes -/

public section
namespace Isolated

open Finset Filter
open scoped Topology Classical
noncomputable section

@[expose] def Exceptions (s t p : ℕ) : Prop :=
  ∃ n : ℕ, n+t=p+s ∧ Good n

@[expose] def mark (P : Prop) : ℝ := if P then 1 else 0

theorem mark_nonneg (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num

theorem avg_le {f g : ℕ → ℝ} {x : ℝ} (hx : 1 < x)
    (h : ∀ p, p.Prime → f p ≤ g p) : avg f x ≤ avg g x :=
  mul_le_mul_of_nonneg_right (sum_le_sum (fun p hp => h p (mem_filter.mp hp).2))
    (div_nonneg (Real.log_pos hx).le (by linarith))

theorem avg_nonneg {f : ℕ → ℝ} {x : ℝ} (hx : 1 < x)
    (h : ∀ p, 0 ≤ f p) : 0 ≤ avg f x := by
  simpa [avg] using (avg_le (f:=fun _ => 0) (g:=f) hx (fun p _ => h p))

private lemma small {A B V T ε : ℝ}
    (e : 0 < ε) (ha : 8/ε < A) (ht : 4/ε < T)
    (hb : T * B ≤ A) (hv : V ≤ A) :
    V + 2*A*(B+1) < A^2*ε := by
  have a : 0 < A := lt_trans (by positivity) ha
  have h : 4 * B ≤ ε * A := by
    rcases le_or_gt B 0 with u|u
    · nlinarith
    have z := mul_lt_mul_of_pos_right ((div_lt_iff₀ e).mp ht) u
    linarith [mul_le_mul_of_nonneg_left hb e.le]
  nlinarith [mul_le_mul_of_nonneg_left h a.le,
    mul_lt_mul_of_pos_left ((div_lt_iff₀ e).mp ha) a]

private lemma major {S : Finset ℕ} {s t : ℕ} (h : ∀ q ∈ S, q.Prime ∧ q%4=3)
    (a : 0 < load S) (p : ℕ) :
    (load S)^2 * mark (Exceptions s t p) ≤
      (total s t S p - load S)^2 + 2*load S*(repeats s t S p + 1) := by
  unfold mark
  split
  · rename_i u
    obtain ⟨n,w,g⟩ := u
    nlinarith [mul_le_mul_of_nonneg_left (few_hits h w g) a.le, sq_nonneg (total s t S p)]
  · have b : 0 ≤ repeats s t S p := by
      apply sum_nonneg
      intro q _
      unfold hit
      split <;> norm_num
    rw [mul_zero]
    positivity

/-- For a fixed nonzero shift s-t, the primes p ≤ x for which p+s-t is
a prime or a sum of two squares have count o(x/log x). -/
theorem rare {s t : ℕ} (ne : s ≠ t) :
    Mean (fun p => mark (Exceptions s t p)) 0 := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact hb.trans_le (avg_nonneg hx (fun _ => mark_nonneg _))
  intro ε e
  obtain ⟨m,hm⟩ := exists_nat_gt (4/ε)
  let T := s+t+m
  have tm : 4/ε < (T:ℝ) := hm.trans_le (by exact_mod_cast (show m ≤ T by unfold T; omega))
  have tt : s+t ≤ T := Nat.le_add_right _ _
  obtain ⟨S,h,l⟩ := many_primes T (8/ε)
  have ha : 8/ε < load S := by
    apply l.trans_le
    apply sum_le_sum
    intro q hq
    have v : (1:ℝ) < q := by exact_mod_cast (h q hq).1.one_lt
    apply one_div_le_one_div_of_le (by linarith : (0:ℝ) < q-1) (by linarith)
  have a : 0 < load S := lt_trans (by positivity) ha
  obtain ⟨V,hV,u⟩ := variance (S:=S) ne
    (fun q w => ⟨(h q w).1,tt.trans_lt (h q w).2.2⟩)
  obtain ⟨B,hB,v⟩ := repeat_mean (S:=S) ne tt
    (fun q w => ⟨(h q w).1,(h q w).2.2⟩)
  have lim := u.add ((v.add Mean.one).scale (2*load S))
  unfold Mean at lim
  have top := lim.eventually (gt_mem_nhds (small e ha tm hB hV))
  filter_upwards [top,eventually_gt_atTop (1:ℝ)] with x hx w
  have m := avg_le w (f:=fun p => (load S)^2 * mark (Exceptions s t p))
    (g:=fun p => (total s t S p - load S)^2 + 2*load S*(repeats s t S p+1))
    (fun p _ => major (fun q u => ⟨(h q u).1,(h q u).2.1⟩) a p)
  have g := m.trans_lt hx
  unfold avg at *
  rw [← mul_sum,mul_assoc] at g
  exact lt_of_mul_lt_mul_left g (sq_nonneg _)

end
end Isolated
