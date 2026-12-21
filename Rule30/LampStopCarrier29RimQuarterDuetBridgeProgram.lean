import Rule30.LampStopCarrier29RimQuarterDuetBridgeBank

/-! Finite chains of independently chosen operands. At any encoded prefix
the next instruction reads the decision while the previous arithmetic
continues. No reset or new starting row occurs between stages. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
open Rearm (Machine)
namespace Chain
abbrev Program := List Bank

def mode : Bool → Program → Bool
  | d,[] => d
  | _,_::_ => false

def install : Bool → Program → RingScan.Tape → RingScan.Tape
  | _,[],s => s
  | d,a::p,s => place d a (install false p s)

def time : Bool → Program → Nat
  | _,[] => 0
  | d,a::p => elapsed d a+time false p

def size : Program → Nat
  | [] => 0
  | a::p => span a+size p

def eval : Program → Nat → Nat
  | [],r => r
  | a::p,r => eval p (Return.update a r)

def runOn : Bool → Program → Nat → Nat
  | _,[],k => k
  | d,a::p,k => code false (eval p (Return.tally (Sensor.running d k 0) a))

variable {x : Row} {d : Bool} {n r k : Nat} {s : RingScan.Tape} {p u v : Program}

theorem acts (d : Bool) (p : Program) (r : Nat) :
    runOn d p (code d r)=code (mode d p) (eval p r) := by
  cases p with
  | nil => rfl
  | cons a p =>
    rw [runOn,(coding d r).2.2.2]
    rfl

theorem validCode (h : Machine x n k (install d p s)) (l : d=true ∨ 0<k) :
    Machine (frame x (time d p)) (n+size p) (runOn d p k) s := by
  induction p generalizing x n k d with
  | nil =>
    rw [time,Ruler.origin,size,Nat.add_zero,runOn]
    exact h
  | cons a p ih =>
    have g := deliver (s:=install false p s) (a:=a) (d:=d) h l
    have z := ih g (valid false _)
    rw [acts,show mode false p=false by cases p <;> rfl] at z
    rw [time,Ruler.add,size,←Nat.add_assoc,runOn]
    exact z

def script (p : Program) : Output.Script where
  size := size p
  time := time true p
  action := runOn true p
  install := install true p
  run h := validCode (d:=true) (p:=p) h (Or.inl rfl)

theorem resume (h : Machine x n (code d r) (install d (u++v) s)) :
    Machine (frame x (time d u)) (n+size u)
      (code (mode d u) (eval u r)) (install (mode d u) v s) := by
  induction u generalizing x n r d with
  | nil =>
    rw [time,Ruler.origin,size,Nat.add_zero,eval,mode]
    exact h
  | cons a u ih =>
    have g := (preserve (a:=a) (s:=install false (u++v) s) h).2.2
    have z := ih g
    rw [show mode false u=false by cases u <;> rfl] at z
    rw [time,Ruler.add,size,←Nat.add_assoc,eval,mode]
    exact z

theorem duration (d : Bool) (u v : Program) :
    time d (u++v)=time d u+time (mode d u) v := by
  induction u generalizing d with
  | nil => simp [time,mode]
  | cons a u ih =>
    rw [List.cons_append,time,time,mode,ih,Nat.add_assoc,show mode false u=false by cases u <;> rfl]

theorem distance (u v : Program) : size (u++v)=size u+size v := by
  induction u with
  | nil => simp [size]
  | cons a u ih => rw [List.cons_append,size,size,ih,Nat.add_assoc]

theorem lastMode (d : Bool) (u v : Program) :
    mode d (u++v)=mode (mode d u) v := by
  cases u <;> cases v <;> rfl

theorem through (d : Bool) (p : Program)
    (h : Machine x n (code d r) (install d p s)) :
    Machine (frame x (time d p)) (n+size p) (code (mode d p) (eval p r)) s := by
  have g := validCode h (valid d r)
  rwa [acts] at g

theorem visit {a : Bank} (h : Machine x n (code d r) (install d (u++a::v) s)) :
    let z := frame x (time d u)
    let m := n+size u
    let f := mode d u
    let q := eval u r
    Cue (frame z (base f)) (m+9717) q (!f) true (Sensor.state false) ∧
    frame z (moment f 0) (-↑(m+9727:Nat))=decide (0<q) ∧
    Machine (frame z (elapsed f a)) (m+span a)
      (code false (Return.update a q)) (install false v s) :=
  preserve (a:=a) (s:=install false v s) (resume (u:=u) (v:=a::v) h)

theorem switch {a : Bank} (h : Machine x n (code d r) (install d (u++a::v) s)) :
    let z := frame x (time d u)
    let m := n+size u
    let f := mode d u
    let q := eval u r
    let g := probe z m f true
    Machine (frame g (cost a+time false v)) (m+span a+size v)
      (code false (eval v (Return.tally (!decide (0<q)) a))) s := by
  have b := diagnostic (a:=a) (s:=install false v s) (resume (u:=u) (v:=a::v) h)
  have e := through false v b
  rwa [show mode false v=false by cases v <;> rfl,←Ruler.add] at e

end Chain
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
