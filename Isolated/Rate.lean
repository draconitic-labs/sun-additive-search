module

public import Isolated.Rare
public import Isolated.Cases
import Mathlib.Tactic

/-! # The frequency of a common unique offset -/

public section
namespace Isolated

open Filter Finset
open scoped Topology Classical
noncomputable section

/-- No other permitted remainder lies within distance B of p. -/
@[expose] def Alone (B p : ℕ) : Prop :=
  ∀ s ≤ B, ∀ t ≤ B, ∀ n : ℕ, n+t=p+s → Good n → s=t

private def pairs (B : ℕ) :=
  (range (B+1) ×ˢ range (B+1)).filter fun z : ℕ×ℕ => z.1 ≠ z.2

private def errors (B p : ℕ) :=
  ∑ z ∈ pairs B, mark (Exceptions z.1 z.2 p)

private lemma tiny (B : ℕ) : Mean (errors B) 0 := by
  let F (z : ℕ×ℕ) (p : ℕ) := mark (Exceptions z.1 z.2 p)
  have each (z : ℕ×ℕ) (u : z ∈ pairs B) : Mean (F z) 0 := by
    simp only [pairs,mem_filter] at u
    exact rare (s:=z.1) (t:=z.2) u.2
  change Mean (fun p => ∑ z ∈ pairs B, F z p) 0
  have h := Mean.total (F:=F) (l:=fun _ => (0:ℝ)) (pairs B) each
  rw [sum_const_zero] at h
  exact h

private lemma pos (B p : ℕ) : 0 ≤ errors B p :=
  by
    unfold errors
    exact sum_nonneg (fun _ _ => mark_nonneg _)

private lemma loss {p B : ℕ} (h : ¬Alone B p) : 1 ≤ errors B p := by
  unfold Alone at h
  push Not at h
  obtain ⟨s,hs,t,ht,n,e,g,ne⟩ := h
  have m : (s,t) ∈ pairs B := by simp [pairs,ne]; omega
  have k : Exceptions s t p := ⟨n,e,g⟩
  have l := single_le_sum (f:=fun z : ℕ×ℕ => mark (Exceptions z.1 z.2 p))
    (fun _ _ => mark_nonneg _) m
  simpa [errors,mark,k] using l

private lemma between {a f : ℕ → ℝ} {c : ℝ} {B : ℕ}
    (main : Mean a c)
    (bounds : ∀ p : ℕ, p.Prime → a p - errors B p ≤ f p ∧ f p ≤ a p) :
    Mean f c := by
  have left := main.sub (tiny B)
  rw [sub_zero] at left
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' left main ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact avg_le hx (fun p pr => (bounds p pr).1)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  exact avg_le hx (fun p pr => (bounds p pr).2)

/-- For each fixed window the proportion of isolated primes tends to one. -/
theorem typical (B : ℕ) : Mean (fun p => mark (Alone B p)) 1 := by
  apply between (B:=B) Mean.one
  intro p _
  unfold mark
  split
  · exact ⟨sub_le_self _ (pos B p),le_rfl⟩
  · exact ⟨sub_nonpos.mpr (loss ‹_›),zero_le_one⟩

private lemma necessary {B p : ℕ} (h : 26 ≤ B) (u : Only B (p+26)) : p%4=1 := by
  obtain ⟨a,b,_,_⟩ := u 26 h
  obtain ⟨_,_,q,_,_,_,odd,e⟩ := a.mpr rfl
  obtain ⟨_,_,x,y,_,g⟩ := b.mpr rfl
  have sq (n : ℕ) : n^2%4=n%2 := by exact_mod_cast Int.sq_emod_four (n:ℤ)
  have v := Nat.add_mod (x^2) (y^2) 4
  rw [sq,sq] at v
  omega

/-- On the prime translates n=p+26, exact uniqueness of offset 26 up to B
holds simultaneously in the four problems with limiting proportion 1/2. -/
theorem common_rate (B : ℕ) (h : 26 ≤ B) :
    Mean (fun p => mark (Only B (p+26))) (1/2) := by
  have main : Mean (fun p => if p ≡ 1 [MOD 4] then 1 else 0) (1/2) := by
    simpa [show Nat.totient 4 = 2 by decide] using Mean.ap
      (by decide : 0 < 4) (by decide : Nat.Coprime 1 4)
  apply between (B:=B) main
  intro p pr
  by_cases u : Only B (p+26)
  · have g : p ≡ 1 [MOD 4] := necessary h u
    rw [mark,ite_eq_left u,ite_eq_left g]
    exact ⟨sub_le_self _ (pos B p),le_rfl⟩
  have v : ¬p ≡ 1 [MOD 4] ∨ ¬Alone B p := by
    by_contra! bad
    have k : p%4=1 := bad.1
    have : Fact p.Prime := ⟨pr⟩
    obtain ⟨x,y,e⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
    exact u (only_of_isolation pr (by omega) e.symm (bad.2 26 h))
  rw [mark,ite_eq_right u]
  rcases v with w|w
  · rw [ite_eq_right w]
    exact ⟨sub_nonpos.mpr (pos B p),le_rfl⟩
  split <;> constructor <;> linarith [loss w]

end
end Isolated
