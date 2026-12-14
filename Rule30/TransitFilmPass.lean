import Rule30.TransitDriftCross
import Rule30.CompassQueueAlarmEdge

/-!
A cut through a finite stack of parallel rays. At each depth a bit
vector gives the time phases when a detector can avoid its target.
From one tick to the next the depth may increase by zero, one or two.
The checker proves that avoiding paths cannot cross the stack.
-/
namespace Rule30.Transit.Film
open Plan.Packed (ones)

def roll (N n x : Nat) :=
  ((x &&& ones N) >>> (n%N)) ||| ((x <<< (N-(n%N))) &&& ones N)

theorem roll_bit {N : Nat} (pos : 0<N) (n x : Nat) {i : Nat} (hi : i<N) :
    (roll N n x).testBit i = x.testBit ((n+i)%N) := by
  have h := Nat.mod_lt n pos
  rw [roll,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_and,Nat.testBit_and,
    Nat.testBit_shiftLeft,Plan.Packed.ones_bit,
    Plan.Packed.ones_bit,decide_eq_true hi,
    Bool.and_true,←Nat.mod_add_mod n N i]
  by_cases e : n%N+i<N
  · rw [decide_eq_true e,decide_eq_false (show ¬i≥N-n%N by omega),
      Nat.mod_eq_of_lt e]
    simp
  rw [decide_eq_false e,decide_eq_true (show i≥N-n%N by omega),
    Nat.mod_eq_sub_mod (show n%N+i≥N by omega),Nat.mod_eq_of_lt (show n%N+i-N<N by omega),
    show i-(N-n%N)=n%N+i-N by omega]
  simp

def turn (N : Nat) := roll N (N-1)

theorem turn_bit {N : Nat} (pos : 0<N) (x t : Nat) :
    (turn N x).testBit ((t+1)%N) = x.testBit (t%N) := by
  rw [turn,roll_bit pos _ _ (Nat.mod_lt _ pos),Nat.add_mod_mod,
    show N-1+(t+1)=t+N by omega,Nat.add_mod_right]

/-- Candidate generation only. Correctness uses the checked closure. -/
def fill (N A x : Nat) : Nat → Nat
  | 0 => x &&& A
  | b+1 => (x ||| turn N (fill N A x b)) &&& A

structure Cut where
  N : Nat
  A : Nat → Nat
  B : Nat

namespace Cut

def seen (s : Cut) : Nat → Nat
  | 0 => s.A 0
  | 1 => s.A 1
  | k+2 => fill s.N (s.A (k+2)) (turn s.N (s.seen k ||| s.seen (k+1))) s.B

def test (s : Cut) (k : Nat) :=
  let z := s.seen (k+2)
  (((turn s.N (s.seen k ||| s.seen (k+1) ||| z) &&& s.A (k+2)) ||| z) == z)

def good (s : Cut) : Nat → Bool
  | 0 => true
  | k+1 => s.test k && s.good k

def shut (s : Cut) (n : Nat) := s.good n && (s.seen n == 0) && (s.seen (n+1) == 0)

variable {s : Cut} {n k i j t : Nat}

theorem closed (h : s.good n=true) (hk : k<n) : s.test k=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [good,Bool.and_eq_true] at h
    by_cases e : k=n
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

def visit (s : Cut) (i t : Nat) := (s.seen i).testBit (t%s.N)=true

theorem exit (h : s.shut n=true) (hi : i<n+2) (a : s.visit i t) : i<n := by
  simp [shut] at h
  apply Classical.byContradiction
  intro e
  rcases show i=n ∨ i=n+1 by omega with rfl|rfl <;> simp [visit,h.1.2,h.2] at a

theorem next (p : 0<s.N) (h : s.good n=true) (hi : i<n) (left : i≤j)
    (right : j≤i+2) (a : s.visit i t)
    (b : (s.A j).testBit ((t+1)%s.N)=true) : s.visit j (t+1) := by
  by_cases l : j<2
  · rcases show j=0 ∨ j=1 by omega with rfl|rfl <;> simpa [visit,seen]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤j by omega)
  rw [Nat.add_comm 2 k] at b ⊢
  have E := closed h (show k<n by omega)
  simp only [test,beq_iff_eq] at E
  have u := congrArg (fun z => Nat.testBit z ((t+1)%s.N)) E
  dsimp only at u
  rw [Nat.testBit_or,Nat.testBit_and,turn_bit p,Nat.testBit_or,Nat.testBit_or,b] at u
  unfold visit at *
  rcases show i=k ∨ i=k+1 ∨ i=k+2 by omega with rfl|rfl|rfl <;> simp [a] at u ⊢ <;> assumption

theorem blocked (p : 0<s.N) (h : s.shut n=true) (r : Nat → Int)
    (start : r 0≤1) (walk : ∀ t, r t≤r (t+1) ∧ r (t+1)≤r t+2)
    (endpt : ∃ t, n≤r t)
    (avoid : ∀ t k : Nat, r t=k → k<n+2 → (s.A k).testBit (t%s.N)=true) : False := by
  have base (t i : Nat) (e : r t=↑i) (u : i≤1) : s.visit i t := by
    have a := avoid t i e (by omega)
    rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> simpa [visit,seen]
  have v (t : Nat) : r t<0 ∨ ∃ i : Nat, r t=i ∧ i<n ∧ s.visit i t := by
    induction t with
    | zero =>
      by_cases z : r 0<0
      · exact .inl z
      have a := base 0 (r 0).toNat (by omega) (by omega)
      exact .inr ⟨_,by omega,exit h (by omega) a,a⟩
    | succ t ih =>
      have := walk t
      by_cases z : r (t+1)<0
      · exact .inl z
      let j := (r (t+1)).toNat
      have e : r (t+1)=j := by unfold j;omega
      have bound : j<n+2 := by rcases ih with l|⟨i,w,g,_⟩ <;> omega
      have a : s.visit j (t+1) := by
        rcases ih with l|⟨i,w,g,b⟩
        · exact base _ _ e (by omega)
        apply next p (by simp [shut] at h;exact h.1.1) g (by omega) (by omega) b
        exact avoid _ _ e bound
      exact .inr ⟨j,e,exit h bound a,a⟩
  obtain ⟨t,a⟩ := endpt
  rcases v t with l|⟨i,w,g,_⟩ <;> omega

end Cut
end Rule30.Transit.Film
