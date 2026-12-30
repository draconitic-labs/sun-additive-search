module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-!
# Long gaps on either side of one prime that is a sum of two squares

A single auxiliary prime for a nonzero shift excludes both primes and sums
of two squares at that shift. The final progression still has a unit residue.
-/

public section

namespace Isolated

/-- The two permitted types of remainder in the four additive problems. -/
@[expose] def Good (n : ℕ) : Prop :=
  n.Prime ∨ ∃ x y : ℕ, n = x^2 + y^2

theorem Good.self_or_square {n q : ℕ} (good : Good n) (hq : q.Prime)
    (h4 : q % 4 = 3) (d : q ∣ n) : q=n ∨ q^2 ∣ n := by
  rcases good with pr|sum
  · exact .inl ((pr.eq_one_or_self_of_dvd q d).resolve_left hq.ne_one)
  right
  by_contra d'
  obtain ⟨a,b,e,w⟩ := Nat.eq_sq_add_sq_iff_eq_sq_mul.mp sum
  rw [e] at d d'
  rcases hq.dvd_mul.mp d with u|v
  · exact d' (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow u) 2) b)
  have hb : b ≠ 0 := by
    rintro rfl
    simp at d'
  exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
    (Nat.mem_primeFactors.mpr ⟨hq,v,hb⟩) w h4

theorem blocked {n q : ℕ} (hq : q.Prime) (h4 : q % 4 = 3) (lt : q < n)
    (h : n ≡ q [MOD q^2]) : ¬ Good n := by
  have d : q ∣ n := (h.dvd_iff (by simp [sq])).2 dvd_rfl
  have d' : ¬ q^2 ∣ n := by
    rw [h.dvd_iff dvd_rfl]
    exact Nat.not_dvd_of_pos_of_lt hq.pos (by nlinarith [hq.two_le])
  intro g
  exact d' ((g.self_or_square hq h4 d).resolve_left lt.ne)

/-- Delete any finite list of nonzero shifts from the union of the primes
and the sums of two squares. The pairs (s,t) stand for the shift s-t. -/
theorem progression (F : Finset (ℕ × ℕ)) :
    ∃ a m : ℕ, 0 < m ∧ a.Coprime m ∧
      ∀ p : ℕ, m < p → p ≡ a [MOD m] → p % 4 = 1 ∧
        ∀ z ∈ F, z.1 ≠ z.2 → ∀ n, n + z.2 = p + z.1 → ¬ Good n := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨1,4,by decide,by decide,fun _ _ h => ⟨h,by simp⟩⟩
  | @insert z F _ ih =>
    obtain ⟨s,t⟩ := z
    obtain ⟨a,m,hm,ha,prior⟩ := ih
    by_cases diff : s = t
    · refine ⟨a,m,hm,ha,fun p hp h => ⟨(prior p hp h).1,?_⟩⟩
      intro z hz ne
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact (ne diff).elim
      exact (prior p hp h).2 z hz ne
    obtain ⟨q,hq,pr,h4⟩ := Nat.forall_exists_prime_gt_and_modEq
      (m+s+t) (q:=4) (a:=3) (by decide) (by decide)
    let b := q+t-s
    have eb : b+s=q+t := by unfold b; omega
    have hb : b.Coprime (q^2) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      rw [pr.coprime_iff_not_dvd]
      intro h
      apply diff
      have hu := congrArg (· % q) eb
      simpa [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,
        Nat.mod_eq_of_lt (show s < q by omega),Nat.mod_eq_of_lt (show t < q by omega)] using hu
    have hmq : m.Coprime (q^2) := by
      apply Nat.Coprime.pow_right
      exact (pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm (by omega))).symm
    obtain ⟨u,ua,ub⟩ := Nat.chineseRemainder hmq a b
    have hc : u.Coprime (m*q^2) := by
      apply Nat.Coprime.mul_right
      · exact ua.gcd_eq.trans ha
      · exact ub.gcd_eq.trans hb
    have h2 : 2 ≤ q := pr.two_le
    refine ⟨u,m*q^2,by positivity,hc,?_⟩
    intro p hp e
    obtain ⟨e₁,e₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hmq).mpr e
    have pm : m < p := lt_of_le_of_lt (Nat.le_mul_of_pos_right m (by positivity)) hp
    obtain ⟨r,c⟩ := prior p pm (e₁.trans ua)
    refine ⟨r,?_⟩
    intro z hz ne n f
    rcases Finset.mem_insert.mp hz with rfl|hz
    · change n+t=p+s at f
      have g : q^2 < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hm) hp
      have u : 2*q ≤ q^2 := by nlinarith
      apply blocked pr h4 (by omega)
      apply Nat.ModEq.add_right_cancel' t
      rw [f,← eb]
      exact (e₂.trans ub).add_right s
    exact c z hz ne n f

/-- At arbitrarily large primes p, every permitted offset d up to B
is the unique one up to B that succeeds at p+d. -/
theorem pattern (B L : ℕ) :
    ∃ p > L, p.Prime ∧ (∃ x y : ℕ, p = x^2 + y^2) ∧
      ∀ d ≤ B, ∀ e ≤ B, ∀ n : ℕ, n+e=p+d → Good n → d=e := by
  obtain ⟨a,m,hm,ha,hit⟩ :=
    progression (Finset.range (B+1) ×ˢ Finset.range (B+1))
  obtain ⟨p,hp,pr,h⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (m+L) hm.ne' ha
  obtain ⟨h4,c⟩ := hit p (by omega) h
  have : Fact p.Prime := ⟨pr⟩
  obtain ⟨x,y,f⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  refine ⟨p,by omega,pr,⟨x,y,f.symm⟩,?_⟩
  intro d hd e he n eq g
  by_contra ne
  exact c (d,e) (by simp; omega) ne n eq g

end Isolated
