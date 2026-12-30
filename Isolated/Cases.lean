module

public import Isolated.Pattern
import Mathlib.Tactic

/-!
# The same unique small offset in four problems of Zhi-Wei Sun

The second argument is the offset. All exponents and coordinates are
natural numbers. The remaining two coordinates in A281976 are ordered.
-/

public section

namespace Isolated

@[expose] def A304081 (n d : ℕ) : Prop :=
  ∃ k m p : ℕ, d = 2^k + (1+n%2)*5^m ∧ Squarefree d ∧
    p.Prime ∧ p % 2 = 1 ∧ p+d=n

@[expose] def A303656 (n d : ℕ) : Prop :=
  ∃ a b x y : ℕ, d = 3^a + 5^b ∧ x^2+y^2+d=n

@[expose] def A308734 (n d : ℕ) : Prop :=
  ∃ a b c f x y : ℕ, d = (2^a*3^b)^2 + (2^c*5^f)^2 ∧ x^2+y^2+d=n

@[expose] def A281976 (n d : ℕ) : Prop :=
  ∃ a b x y : ℕ, d = a^2+b^2 ∧ IsSquare a ∧ IsSquare (a+24*b) ∧
    x ≤ y ∧ x^2+y^2+d=n

@[expose] def Only (B n : ℕ) : Prop :=
  ∀ d ≤ B, (A304081 n d ↔ d=26) ∧ (A303656 n d ↔ d=26) ∧
    (A308734 n d ↔ d=26) ∧ (A281976 n d ↔ d=26)

theorem only_of_isolation {B p x y : ℕ} (prime : p.Prime) (po : p%2=1)
    (f : p=x^2+y^2) (unique : ∀ d ≤ B, ∀ r : ℕ, r+d=p+26 → Good r → 26=d) :
    Only B (p+26) := by
  have parity : (p+26)%2 = 1 := by omega
  have sq : Squarefree (26 : ℕ) := by
    change Squarefree ((2:ℕ)*13)
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 13)).mpr
      ⟨(Nat.prime_iff.mp Nat.prime_two).squarefree,
       (Nat.prime_iff.mp (by decide : Nat.Prime 13)).squarefree⟩
  intro d hd
  have first {r : ℕ} (h : r+d=p+26) (g : Good r) : d=26 :=
    (unique d hd r h g).symm
  have two {u v : ℕ} (h : u^2+v^2+d=p+26) : d=26 :=
    first h (.inr ⟨u,v,rfl⟩)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨_,_,q,_,_,hq,_,e⟩
    exact first e (.inl hq)
  · rintro rfl
    exact ⟨4,1,p,by rw [parity]; decide,sq,prime,po,rfl⟩
  · rintro ⟨_,_,_,_,_,e⟩
    exact two e
  · rintro rfl
    exact ⟨0,2,x,y,by decide,congrArg (· + 26) f.symm⟩
  · rintro ⟨_,_,_,_,_,_,_,e⟩
    exact two e
  · rintro rfl
    exact ⟨0,0,0,1,x,y,by decide,congrArg (· + 26) f.symm⟩
  · rintro ⟨_,_,_,_,_,_,_,_,e⟩
    exact two e
  · rintro rfl
    rcases le_total x y with le|le
    · exact ⟨1,5,x,y,by decide,⟨1,rfl⟩,⟨11,rfl⟩,le,congrArg (· + 26) f.symm⟩
    exact ⟨1,5,y,x,by decide,⟨1,rfl⟩,⟨11,rfl⟩,le,by rw [add_comm (y^2),← f]⟩

/-- For any fixed bound B ≥ 26 there are arbitrarily large integers
at which all four questions have 26 as their only working offset ≤ B. -/
theorem common_offset (B L : ℕ) (hB : 26 ≤ B) :
    ∃ n > L, n > B ∧ ∀ d ≤ B,
      (A304081 n d ↔ d=26) ∧ (A303656 n d ↔ d=26) ∧
      (A308734 n d ↔ d=26) ∧ (A281976 n d ↔ d=26) := by
  obtain ⟨p,hp,prime,⟨x,y,f⟩,unique⟩ := pattern B (B+L)
  have po : p%2 = 1 := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  exact ⟨p+26,by omega,by omega,only_of_isolation prime po f (unique 26 hB)⟩

end Isolated
