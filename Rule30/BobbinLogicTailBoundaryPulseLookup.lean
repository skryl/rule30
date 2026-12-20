import Rule30.BobbinLogicTailBoundaryPulsePostLive

/-! A delay line turns an arbitrary truth table into one synchronous
cell. The argument applies to any table size for which the two
finite mask equalities are satisfied. The pulse prefix holds the
initial cells fixed for twelve ticks per unit of the address. The
fence then releases a deterministic suffix with a sample for each
address. Unspecified later trits and all western cells are free. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Lookup
open TwentyThree.ArrayBit.Parallel.Ripple (history)


def march : Nat → Strip → Strip
  | 0,a => a
  | t+1,a => Range.advance (march t a)

def checks (r f : Nat) : Nat → Strip → Bool
  | 0,_ => true
  | k+1,a =>
    (if f.testBit k then a.1.testBit (r+1) else a.2.testBit (r+1)) &&
      checks r f k (march 12 a)

def valid (r t k f w : Nat) : Bool :=
  Repeat.manyBits history w % 2^(r+2) == w &&
    checks r f k (march t (Range.pack (Repeat.manyBits fence.reverse w) r))

variable {x s : Tape} {n i r w k t f : Nat} {a : Strip}

theorem advance (h : Range.Inside x n r a) (t : Nat) :
    Range.Inside (steps x t) n r (march t a) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.step

theorem selected (h : Range.Inside x n r a) (c : checks r f k a=true) (l : i<k) :
    steps x (12*(k-1-i)) (n+2+(r+1))=f.testBit i := by
  induction k generalizing x a with
  | zero => omega
  | succ k ih =>
    rw [checks,Bool.and_eq_true] at c
    by_cases e : i=k
    · subst i
      rw [show 12*(k+1-1-k)=0 by omega]
      have d := h (r+1) (by omega)
      have m := c.1
      change x _ = _
      rw [Range.readCell,fits] at d
      split at m <;> simp_all
    rw [show 12*(k+1-1-i)=12+12*(k-1-i) by omega,steps_add]
    exact ih (advance h 12) c.2 (by omega)

theorem retained (c : Repeat.manyBits history w % 2^(r+2)=w)
    (q : Distance x n i) (d : Window x n (r+2) w.testBit) :
    Window (steps x (12*i)) n (r+2) w.testBit := by
  have p : ∀j<r+2,fillTrace history w.testBit j=w.testBit j := by
    intro j l
    have e := congrArg (fun z : Nat => z.testBit j) c
    simpa [Repeat.many_ok,Nat.testBit_mod_two_pow,l] using e
  induction i generalizing x with
  | zero => exact d
  | succ i ih =>
    rw [Nat.add_comm i] at q
    have u := q.split
    rw [Nat.add_comm i,Nat.mul_add,steps_add]
    apply ih u.2
    intro j l
    change drop (steps x (12*1)) n j=_
    have y : trace (steps x (12*1)) n (12*1)=history := u.1
    rw [Repeat.before,y]
    exact (fillLocalMany (x:=drop x n) (y:=w.testBit) d _ j l).trans (p j l)

theorem verify (hn : 2≤n) (hi : i<k) (q : Future x n ((stack i).reverse++fence))
    (c : valid r t k f w=true) (d : Window x n (r+2) w.testBit) :
    steps x (26+t+12*(k-1)) (n+(r+1))=f.testBit i := by
  rw [valid,Bool.and_eq_true,beq_iff_eq] at c
  obtain ⟨h,u⟩ := Live.split q
  rw [Fifteen.At,stack,train_size] at h
  rw [stack,train_size,Future,show fence.length=26 by rfl] at u
  have z := retained c.1 (show Distance x n i from h) d
  have e : Window (steps (steps x (12*i)) 26) n (r+2) (Repeat.manyBits fence.reverse w).testBit := by
    intro j l
    change drop (steps (steps x (12*i)) 26) n j=_
    rw [Repeat.before,u,←Repeat.many_ok]
    exact fillLocalMany (x:=drop (steps x (12*i)) n) (y:=w.testBit) z _ _ l
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 n] at *
  have y := selected (advance (Range.inside (l:=r) e) t) c.2 hi
  rw [show 26+t+12*(k-1)=12*i+26+t+12*(k-1-i) by omega,steps_add,steps_add,steps_add]
  exact y

end Lookup
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
