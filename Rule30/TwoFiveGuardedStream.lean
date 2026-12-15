import Rule30.TwoFiveGuarded

/-! One compiled tape for any prescribed sequence of guarded
operations. Its prefix is determined by a finite prefix of the
operations, independently of the input bit. -/
namespace Rule30.Two.Feedback.Five.Guarded
open Rotor.Front (shift)
open Ruler (frame)
open Routing.Op (LeftEq Pins)

abbrev Stream := Nat → Tile

def build (p : Stream) (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => (p i).make (build p (i+1) n)

def tape (p : Stream) (i : Nat) : Row := fun j => build p i (-j).toNat j

def seed (p : Stream) (q : Bool) : Row := fun j =>
  if j<0 then tape p 0 j else if j=0 then q else decide (j=1)

def time (p : Stream) : Nat → Nat
  | 0 => 0
  | i+1 => time p i+(p i).ticks

def width (p : Stream) : Nat → Nat
  | 0 => 0
  | i+1 => width p i+(p i).cells

def value (p : Stream) (q : Bool) : Nat → Bool
  | 0 => q
  | i+1 => (p i).act (value p q i)

def stage (p : Stream) (x : Row) (i : Nat) := after x (time p i) (width p i)

variable {x : Row} {p : Stream} {i k n m : Nat}

theorem built (p : Stream) (i : Nat) (hn : k≤n) (hm : k≤m) :
    Pins (build p i n) k (build p i m) := by
  induction k generalizing n m i with
  | zero => intro j lo hi;omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [build,build]
        intro j lo hi
        exact (p i).preserve (ih (i+1) (by omega : k≤n) (by omega : k≤m)) j
          (by have := (p i).pos;omega) hi

theorem fixed (p : Stream) (i n : Nat) : Pins (tape p i) n (build p i n) := by
  intro j lo hi
  exact built p i (Nat.le_refl (-j).toNat) (by omega) j (by omega) hi

theorem supply (p : Stream) (i : Nat) :
    LeftEq (tape p i) ((p i).make (tape p (i+1))) := by
  intro j hi
  let k := (-j).toNat
  have e := fixed p i (k+1) j (by unfold k;omega) hi
  rw [build] at e
  exact e.trans ((p i).preserve (fixed p (i+1) k) j (by unfold k;omega) hi).symm

theorem next (p : Stream) (x : Row) (i : Nat) :
    stage p x (i+1)=(p i).exit (stage p x i) := by
  rw [stage,time,width,←after_after]
  rfl

theorem living (a : LeftEq x (tape p 0)) (g : x 1=true) (i : Nat) :
    let y := stage p x i
    LeftEq y (tape p i) ∧ y 0=value p (x 0) i ∧ y 1=true ∧ (p i).Observed y := by
  have live (u : Nat) :
      LeftEq (stage p x u) (tape p u) ∧ stage p x u 0=value p (x 0) u ∧ stage p x u 1=true := by
    induction u with
    | zero =>
      have e : stage p x 0=x := by funext j;simp [stage,time,width,after,shift,Ruler.origin]
      rw [e,value]
      exact ⟨a,rfl,g⟩
    | succ u ih =>
      obtain ⟨_,b,c,h⟩ := (p u).send (ih.1.trans (supply p u)) ih.2.2
      rw [next,value,←ih.2.1]
      exact ⟨b,c,h⟩
  obtain ⟨a,b,c⟩ := live i
  exact ⟨a,b,c,((p i).send (a.trans (supply p i)) c).1⟩

theorem execute (p : Stream) (q : Bool) (i : Nat) :
    let y := stage p (seed p q) i
    LeftEq y (tape p i) ∧ y 0=value p q i ∧ y 1=true ∧ (p i).Observed y := by
  have a : LeftEq (seed p q) (tape p 0) := fun _ hi => if_pos hi
  have g : seed p q 1=true := by simp [seed]
  have r := living a g i
  rwa [show seed p q 0=q by simp [seed]] at r

theorem single (p : Stream) (j : Int) : seed p false j≠seed p true j ↔ j=0 := by
  by_cases e : j=0
  · simp [seed,e]
  simp [seed,e]

theorem site (p : Stream) (x : Row) (i : Nat) (j : Int) :
    stage p x i j=Rule30.run x (time p i) (j+time p i-width p i) := by
  rw [stage,after,shift,frame]
  congr 1
  omega

end Rule30.Two.Feedback.Five.Guarded
