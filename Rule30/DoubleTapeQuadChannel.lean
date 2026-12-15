import Rule30.DoubleTapeQuadBank
import Rule30.DoubleTapeQuadAlter

/-!
Stationary byte arithmetic on a common lower tape. A channel may
supply an equal waiting time before every launch, for example when
one fixed detector is shared by all prefix lengths.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic
open Two.Feedback
open Five.Triple (Kind Flags Stage)
open Five.PairLatch (value)
set_option Elab.async false

structure Channel (p : Stream) (n : Nat) where
  delay : Nat
  floor : Nat → Row
  issue : ∀ {i x q}, i<n → Down x (floor i) → Mode x q →
    Down (run x delay) ((p i).make (floor (i+1))) ∧ Mode (run x delay) q

namespace Channel

def plain (p : Stream) (n : Nat) : Channel p n where
  delay := 0
  floor := Stream.tape p
  issue := by
    intro i x q _ a b
    have e : Stream.Ready p i x q := ⟨a,b⟩
    exact ⟨e.prepared,b⟩

variable {p : Stream} {n i j k : Nat} {c : Channel p n} {x : Row} {q : State}
  {u : Bank} {r : Kind}

def span (c : Channel p n) := c.delay+9170
def rows (c : Channel p n) (x : Row) := Bank.rows x c.span c.delay
def time (c : Channel p n) (u : Bank) := c.span*u.n
def Ready (c : Channel p n) (i : Nat) (x : Row) (q : State) := Down x (c.floor i) ∧ Mode x q

def Fits (p : Stream) (i : Nat) (u : Bank) (r : Kind) :=
  ∀ j<u.n, p (i+j)=u.script r j

theorem Ready.block (h : Ready c (i+j) x q) (a : Fits p i u r)
    (room : i+u.n≤n) (lt : j<u.n) :
    (u.bytes j).Trace (Bank.mode r j) (run x c.delay) q ∧
    Ready c (i+j+1) (run x c.span) ((u.bytes j).next (Bank.mode r j) q) := by
  obtain ⟨d,m⟩ := c.issue (by omega : i+j<n) h.1 h.2
  rw [a j lt,Bank.script] at d
  rw [span,run_add]
  exact Byte.send (u:=u.bytes j) (p:=Bank.mode r j) d m

theorem Ready.walk (h : Ready c i x q) (a : Fits p i u r)
    (room : i+u.n≤n) (le : j≤u.n) :
    Ready c (i+j) (run x (c.span*j)) (u.state r q j) := by
  induction j with
  | zero => rw [Nat.mul_zero,run,Nat.add_zero];exact h
  | succ j ih =>
    rw [Nat.mul_succ,run_add,Bank.step]
    exact ((ih (by omega)).block a room (by omega)).2

theorem Ready.send (h : Ready c i x q) (a : Fits p i u r) (room : i+u.n≤n) :
    u.trace r (c.rows x) q u.n ∧ Ready c (i+u.n) (run x (c.time u)) (u.next r q) := by
  refine ⟨?_,h.walk a room (Nat.le_refl _)⟩
  intro j lt
  rw [rows,Bank.rows,run_add]
  exact ((h.walk a room (Nat.le_of_lt lt)).block a room lt).1

private theorem lower_value (u v : List Bool) :
    value (u++v)=value u+2^u.length*value v := by
  induction u with
  | nil => simp [value]
  | cons d u ih =>
    rw [List.cons_append,value,value,List.length_cons,Nat.pow_succ,ih,Nat.mul_right_comm]
    omega

theorem low_two (e : u.amount=2) {j : Nat} (lt : j<u.n) :
    value (u.lower (j+1))=2 ∧
    value (u.bytes j).bits=(if j=0 then 2 else 0) := by
  have a (k : Nat) (v : value (u.lower (k+1))=2) :
      value (u.lower k)=2 ∧ value (u.bytes k).bits=0 ∨ k=0 ∧ value (u.bytes k).bits=2 := by
    rw [Bank.lower,lower_value,u.length] at v
    by_cases g : k=0
    · subst k
      exact Or.inr ⟨rfl,by simpa [Bank.lower,value] using v⟩
    have y : value (u.bytes k).bits=0 := by
      by_cases b : value (u.bytes k).bits=0
      · exact b
      have m : 3<2^(8*k) := Nat.lt_of_lt_of_le (show 3<(2:Nat)^2 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have z := Nat.mul_le_mul_left (2^(8*k)) (show 1≤value (u.bytes k).bits by omega)
      rw [Nat.mul_one] at z
      omega
    rw [y,Nat.mul_zero,Nat.add_zero] at v
    exact Or.inl ⟨v,y⟩
  have down (k : Nat) (b : j<k) (v : value (u.lower k)=2) :
      value (u.lower (j+1))=2 := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases g : j=k
      · rwa [g]
      rcases a k v with z|z
      · exact ih (by omega) z.1
      omega
  have h := down u.n lt e
  refine ⟨h,?_⟩
  rcases a j h with z|z
  · rw [if_neg]
    · exact z.2
    intro b
    rw [b] at z
    exact (by decide : value ([] : List Bool)≠2) z.1
  rw [if_pos z.1,z.2]

theorem two_state (e : u.amount=2) (lt : j<u.n) :
    u.state .initial 3 j=Alter.need (decide (j=0)) := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [(u.carried .initial 3 j).2]
    have g : 2≤(u.lower (j+1)).length := by rw [u.length];omega
    have v := Flags.shortage 3 (u.lower (j+1)) g
    rw [(low_two e (show j<u.n by omega)).1] at v
    exact Fin.ext v

theorem after (h : Ready c (i+(j+1)) x q) (a : Fits p i u .initial)
    (room : i+u.n≤n) (e : u.amount=2) (le : j+1+k≤u.n) :
    Ready c (i+(j+1+k)) (run x (c.span*k)) q := by
  induction k with
  | zero => rw [Nat.mul_zero,run];exact h
  | succ k ih =>
    have b := ((ih (by omega)).block a room (by omega)).2
    have r := (low_two e (show j+1+k<u.n by omega)).2
    rw [if_neg (by omega)] at r
    rw [Bank.mode,if_neg (by omega),Byte.high,if_pos r] at b
    rw [Nat.mul_succ,run_add]
    exact b

end Channel
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic
