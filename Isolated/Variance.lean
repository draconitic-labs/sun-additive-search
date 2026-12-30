module

public import Isolated.Means
public import Isolated.Pattern
import Mathlib.Tactic

/-! # Second moment of the number of divisibility conditions that hold -/

public section
namespace Isolated

open Finset
noncomputable section
variable {s t : ℕ}

@[expose] def weight (q : ℕ) : ℝ := 1/((q:ℝ)-1)
@[expose] def load (S : Finset ℕ) := ∑ q ∈ S, weight q
@[expose] def total (s t : ℕ) (S : Finset ℕ) (p : ℕ) := ∑ q ∈ S, hit s t q p
@[expose] def repeats (s t : ℕ) (S : Finset ℕ) (p : ℕ) := ∑ q ∈ S, hit s t (q^2) p

private lemma centered (ne : s ≠ t) {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (lt : s+t < q) (lr : s+t < r) :
    Mean (fun p => (hit s t q p - weight q) * (hit s t r p - weight r))
      (if q=r then weight q - (weight q)^2 else 0) := by
  have u : Mean (hit s t q) (weight q) := hit_prime ne hq lt
  have v : Mean (hit s t r) (weight r) := hit_prime ne hr lr
  have prod : Mean (fun p => hit s t q p * hit s t r p)
      (if q=r then weight q else weight q * weight r) := by
    split
    · subst r
      have id : (fun p => hit s t q p * hit s t q p) = hit s t q := by
        ext
        simp only [hit]
        split <;> norm_num
      rw [id]
      exact u
    · exact hit_cross ne hq hr lt lr ‹q ≠ r›
  have m := ((prod.sub (u.scale (weight r))).sub (v.scale (weight q))).add
    (Mean.one.scale (weight q * weight r))
  convert m using 1
  · ext; ring
  · split_ifs with e
    · subst r; ring
    ring

theorem variance {S : Finset ℕ} (ne : s ≠ t)
    (good : ∀ q ∈ S, q.Prime ∧ s+t < q) :
    ∃ V ≤ load S, Mean (fun p => (total s t S p - load S)^2) V := by
  let d (q : ℕ) := weight q - (weight q)^2
  let f (q p : ℕ) := hit s t q p - weight q
  have row (q : ℕ) (hq : q ∈ S) : Mean (fun p => ∑ r ∈ S, f q p * f r p) (d q) := by
    have w : ∀ r ∈ S, Mean (fun p => f q p * f r p) (if q=r then d q else 0) := by
      intro r hr
      exact centered ne (good q hq).1 (good r hr).1 (good q hq).2 (good r hr).2
    simpa [hq] using Mean.total S (F:=fun r p => f q p * f r p)
      (l:=fun r => if q=r then d q else 0) w
  refine ⟨∑ q ∈ S, d q, sum_le_sum (fun q _ => sub_le_self _ (sq_nonneg _)),?_⟩
  have w := Mean.total S (F:=fun q p => ∑ r ∈ S, f q p * f r p) (l:=d) row
  convert w using 1
  ext
  simp [sq,← mul_sum,← sum_mul,f,load,total,sum_sub_distrib]

theorem repeat_mean {S : Finset ℕ} {T : ℕ} (ne : s ≠ t) (hT : s+t ≤ T)
    (good : ∀ q ∈ S, q.Prime ∧ T < q) :
    ∃ W : ℝ, T * W ≤ load S ∧ Mean (repeats s t S) W := by
  let r (q : ℕ) := 1/(q:ℝ)*weight q
  refine ⟨∑ q ∈ S, r q,?_,?_⟩
  · unfold load
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    obtain ⟨u,v⟩ := good q hq
    have l : (1:ℝ) < q := by exact_mod_cast u.one_lt
    have w : 0 ≤ weight q := by unfold weight; positivity
    unfold r
    rw [← mul_assoc,mul_one_div]
    exact mul_le_of_le_one_left w ((div_le_one (by linarith : (0:ℝ) < q)).2
      (by exact_mod_cast v.le))
  exact Mean.total S (F:=fun q => hit s t (q^2)) (l:=r)
    (fun q u => hit_square ne (good q u).1 (hT.trans_lt (good q u).2))

theorem few_hits {S : Finset ℕ} (good : ∀ q ∈ S, q.Prime ∧ q%4=3)
    {p n : ℕ} (eq : n+t=p+s) (h : Good n) :
    total s t S p ≤ repeats s t S p + 1 := by
  have b (q : ℕ) (hq : q ∈ S) :
      hit s t q p ≤ hit s t (q^2) p + if q=n then 1 else 0 := by
    have iff (m : ℕ) : p+s ≡ t [MOD m] ↔ m ∣ n := by
      rw [← eq,← Nat.modEq_zero_iff_dvd]
      exact ⟨fun k => Nat.ModEq.add_right_cancel' t (by simpa using k),
        fun k => by simpa using k.add_right t⟩
    simp only [hit,iff]
    have := h.self_or_square (good q hq).1 (good q hq).2
    split_ifs <;> norm_num
    grind
  have g := sum_le_sum b
  rw [sum_add_distrib] at g
  refine g.trans (add_le_add_right ?_ _)
  simp only [sum_ite_eq']
  split <;> norm_num

end
end Isolated
