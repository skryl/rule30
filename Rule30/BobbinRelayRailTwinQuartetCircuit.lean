import Rule30.BobbinRelayRailTwinQuartetAdderRun
import Rule30.BobbinRelayRailTwinQuartetTransducerRun

/-!
A common zero-count entrance and terminal score for two-input
programs. The initial Boolean and both input streams remain separate.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3900

structure Circuit where
  script : Line.Script
  width : Nat
  time : Nat
  state : Tape → Tape → Bool → Nat → Label
  count : Tape → Tape → Bool → Nat → Nat
  uniform : Line.Uniform script width time
  start : ∀u v c,state u v c 0=input c false
  base : ∀u v c,count u v c 0=0
  action : ∀u v c,Line.Correct script u v (state u v c) (count u v c)

namespace Circuit

def adder : Circuit where
  script := Adder.program
  width := 17353
  time := 12975
  state u v c k := input (Adder.carryIn u v c k) false
  count u v c := Adder.tally (Adder.result u v c)
  uniform := Adder.uniform
  start _ _ _ := rfl
  base _ _ _ := rfl
  action u v c := by simpa only [Nat.zero_add] using Adder.correct u v c 0

def index (c : Bool) : Transducer.State := if c then 2 else 0

def machine (f : Transducer.Script) : Circuit where
  script := Transducer.program f
  width := 640785
  time := 479460
  state u v c k := Transducer.label (Transducer.state f u v (index c) k)
  count u v c := Transducer.count f u v (index c)
  uniform := Transducer.uniform f
  start _ _ c := by cases c <;> rfl
  base _ _ _ := rfl
  action u v c := by simpa only [Nat.zero_add] using Transducer.correct f u v (index c) 0

def extra : Label → Bool
  | .c | .d => true
  | _ => false

def total (p : Circuit) (u v : Tape) (c : Bool) (k : Nat) :=
  p.count u v c k+(extra (p.state u v c k)).toNat

theorem sum (u v : Tape) (c : Bool) (k : Nat) :
    adder.total u v c k=Adder.tally (Adder.result u v c) k+(Adder.carryIn u v c k).toNat := by
  change _+(extra (input (Adder.carryIn u v c k) false)).toNat=_
  cases Adder.carryIn u v c k <;> rfl

theorem terminal (f : Transducer.Script) (u v : Tape) (c : Bool) (k : Nat) :
    (machine f).total u v c k=Transducer.count f u v (index c) k+
      (decide (Transducer.state f u v (index c) k=2)).toNat := by
  have e : ∀j,extra (Transducer.label j)=decide (j=2) := by decide
  exact congrArg (fun a=>Transducer.count f u v (index c) k+Bool.toNat a) (e _)

def body (p : Circuit) (u v : Tape) (j : Nat) := Line.field p.script u v 0 j

variable {p : Circuit} {u v x s : Tape} {n j k i r : Nat} {c : Bool}

theorem run (h : AtLabel x n 0 (input c false)) (d : drop x n=p.body u v j s) :
    AtLabel (steps x (p.time*j)) (n+p.width*j) (p.count u v c j) (p.state u v c j) ∧
    drop (steps x (p.time*j)) (n+p.width*j)=s := by
  have e : AtLabel x n (p.count u v c 0) (p.state u v c 0) := by rwa [p.base,p.start]
  have z := p.uniform.execute (p.action u v c) e d
  rw [Nat.zero_add] at z
  exact z

theorem wiring (e : r%15=6) (l : k<j) (a : i<p.width) (u v s : Tape) :
    Closure.prepare r (p.body u v j s) (p.width*k+i)=(Line.pinout (p.script k) i).read (u k) (v k) :=
  p.uniform.raw e l a u v s

end Circuit
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
