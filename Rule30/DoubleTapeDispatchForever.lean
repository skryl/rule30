import Rule30.DoubleTapeDispatchCircuit

/-! Infinite carry feedback, with either register and either
polarity at every round. The same prepared orbit works at every
depth. A carry change propagates through all later rounds. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
open Ruler
open Routing.Op (LeftEq)
open Two.Feedback.Five
set_option Elab.async false

abbrev Script := Nat → Bool × Bool

def plan (s : Script) (i : Nat) := tile (s i).1 (s i).2
def seed (s : Script) := Guarded.seed (plan s)
def stage (s : Script) (q : Bool) := Guarded.stage (plan s) (seed s q)
def time (s : Script) := Guarded.time (plan s)
def size (s : Script) := Guarded.width (plan s)
def position (s : Script) (i : Nat) : Int := time s i-(size s i:Int)
def Active (s : Script) (i : Nat) (x : Row) :=
  LeftEq x (Guarded.tape (plan s) i) ∧ x 1=true

variable {s : Script} {i n : Nat} {x : Row}

theorem time.step (s : Script) (i : Nat) :
    time s (i+1)=time s i+period (s i).1 := rfl

theorem size.step (s : Script) (i : Nat) :
    size s (i+1)=size s i+span (s i).1 := rfl

theorem stage.step (s : Script) (q : Bool) (i : Nat) :
    stage s q (i+1)=destination (stage s q i) (s i).1 :=
  Guarded.next (plan s) _ _

theorem stage.physical (s : Script) (q : Bool) (i : Nat) (j : Int) :
    stage s q i j=run (seed s q) (time s i) (j+position s i) := by
  rw [stage,Guarded.site,position,Int.add_sub_assoc]
  rfl

theorem Active.input (h : Active s i x) :
    LeftEq x (source (s i).1 (s i).2 (Guarded.tape (plan s) (i+1))) :=
  h.1.trans (Guarded.supply _ _)

theorem Active.next (h : Active s i x) :
    let c := (s i).1
    let y := destination x c
    let z := altered x c
    Round x c ∧ Active s (i+1) y ∧ y 0=(x 0 ^^ (s i).2) ∧
    Active s (i+1) z ∧ z 0=(!y 0) := by
  obtain ⟨r,a,b⟩ := send h.input h.2
  exact ⟨r,⟨a.1,a.2.2⟩,a.2.1,⟨b.1,b.2.2⟩,(emit h.input h.2).2⟩

theorem active (s : Script) (q : Bool) (i : Nat) : Active s i (stage s q i) :=
  let a := Guarded.execute (plan s) q i
  ⟨a.1,a.2.2.1⟩

theorem forever (s : Script) (q : Bool) (i : Nat) :
    let x := stage s q i
    let y := stage s q (i+1)
    let c := (s i).1
    let b := (s i).2
    Round x c ∧ y 1=true ∧ y 0=(x 0 ^^ b) ∧ y 0=(copied x c ^^ (c ^^ b)) := by
  have h := active s q i
  dsimp only
  rw [stage.step]
  exact ⟨h.next.1,h.next.2.1.2,h.next.2.2.1,(emit h.input h.2).1⟩

def replay (s : Script) (q : Bool) (i : Nat) : Nat → Row
  | 0 => altered (stage s q i) (s i).1
  | n+1 => destination (replay s q i n) (s (i+1+n)).1

theorem replay.live (s : Script) (q : Bool) (i n : Nat) :
    Active s (i+1+n) (replay s q i n) ∧ replay s q i n 0=(!stage s q (i+1+n) 0) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,replay,stage.step]
    exact (active s q i).next.2.2.2
  | succ n ih =>
    rw [←Nat.add_assoc,stage.step,replay,ih.1.next.2.2.1,(active s q _).next.2.2.1,ih.2]
    refine ⟨ih.1.next.2.1,?_⟩
    cases stage s q (i+1+n) 0 <;> cases (s (i+1+n)).2 <;> decide

theorem persistent (s : Script) (q : Bool) (i n : Nat) :
    let m := i+1+n
    let x := stage s q m
    let y := replay s q i n
    let c := (s m).1
    Round x c ∧ Round y c ∧ y 0=(!x 0) ∧ y 1=true ∧
    due (later y 608) 6=(!due (later x 608) 6) ∧ copied y c=(!copied x c) := by
  obtain ⟨a,r⟩ := replay.live s q i n
  have h := (active s q (i+1+n)).next.1
  have g := a.next.1
  dsimp only
  refine ⟨h,g,r,a.2,?_,?_⟩
  · rw [g.1.2.2.2.1,h.1.2.2.2.1,r]
  rw [g.2.2,h.2.2,g.1.2.2.2.1,h.1.2.2.2.1,r]
  cases stage s q (i+1+n) 0 <;> cases (s (i+1+n)).1 <;> decide

theorem periodic (s : Script) (q : Bool) (i k : Nat) (pos : 0<k)
    (h : ∀ j, i≤j → s (j+k)=s j) : Pulse.eventuallyRepeats (seed s q) :=
  Guarded.periodic (plan s) q i k pos (fun j hj => by rw [plan,plan,h j hj])

theorem single (s : Script) (j : Int) : seed s false j≠seed s true j ↔ j=0 :=
  Guarded.single _ _

theorem right (s : Script) (q : Bool) (j : Int) (hi : 1<j) : seed s q j=false := by
  rw [seed,Guarded.seed,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
