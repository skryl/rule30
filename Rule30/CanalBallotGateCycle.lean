import Rule30.CanalBallotGateClock
import Rule30.WatchHeadCanalMeterThirteenCycleClock

/-!
The sender is a bounded cyclic tag computation with three phases
(0, 1, 01). Commands zero through seven use a ten-site window,
one display per ordinary tick. Commands eight and nine expose the
two generated decision bits. All slots use only literal cells and
their complements.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate.Tag
open Compass.Pulse (Word)
open Meter.Thirteen
open Meter.Thirteen.Cycle (slot)
open Poll (post)
set_option Elab.async false

/-- Sites 50 through 59 in increasing order. -/
def early (f : Fin 10 → Bool) : Nat → Word
  | 0 => [!f 2,f 4,f 3]
  | 1 => [!f 5,f 2] ++ slot (f 3) (!f 3)
  | 2 => [!f 1] ++ slot (!f 3) (f 3) ++ slot (!f 5) (!f 1)
  | 3 => slot (f 4) (f 2) ++ [f 3,!f 3] ++ slot (f 3) (f 3)
  | 4 => [!f 4] ++ slot (!f 0) (f 2) ++ slot (!f 8) (f 1) ++ slot (!f 3) (f 3)
  | 5 => [!f 3] ++ slot (f 9) (f 3) ++ slot (f 3) (f 3)
  | 6 => slot (f 3) (!f 4) ++ [!f 5] ++ slot (f 5) (f 5)
  | 7 => slot (!f 7) (f 3) ++ slot (f 7) (!f 2) ++ slot (f 7) (f 2)
  | _ => []

def window (x : Row) (d : Int) (i : Fin 10) := x (d+1+↑(49+i.val:Nat))
def eighth (x : Row) (d : Int) := slot (x (d+50)) (x (d+49)) ++ [x (d+47)]
def ninth (x : Row) (d : Int) := slot (!x (d+44)) (x (d+43)) ++ [x (d+40)]

def later (x : Row) (k : Nat) : Word :=
  match (k-8)%3 with
  | 0 => slot (!x (-3)) (x (-7))
  | 1 => slot (!x 1) (x 0) ++ [x (-1)]
  | _ => [x (-2)]

def offset (n : Nat) := 208+1677*n
def time (n k : Nat) :=
  if k<8 then k else if k=8 then 63 else if k=9 then 86 else offset n+Cycle.time k
def tape (n : Nat) (x : Row) (k : Nat) :=
  if k<8 then early (window x (post n)) k else if k=8 then eighth x (post n)
  else if k=9 then ninth x (post n) else later x k
def read (n : Nat) (y : Nat → Row) (k : Nat) := tape n (y (time n k)) k

/-- A switch substitutes the other branch from that command forward. -/
def choice (a b s : Bool) : Two.Data := if s then (true,!(!a && b)) else (!a,b)

theorem positive (a b u v : Bool) :
    Two.positive (choice a b (u ^^ v))=result a b u v := by
  cases a <;> cases b <;> cases u <;> cases v <;> rfl

theorem increasing (n k : Nat) : time n k<time n (k+1) := by
  have h := Cycle.increasing k
  unfold time offset
  repeat' first | omega | split

variable {x : Row} {d : Int} {a b u v : Bool} {n k : Nat}

set_option maxHeartbeats 2400000 in
private theorem batch : ∀ a b : Bool,∀ i : Fin 8,
    let z := advance i.val 11 (word a b)
    toward i.val 11 (word a b) z=true ∧
    early (fun j => z.testBit (49+j.val)) i.val=(Cycle.current (!a,b) i.val).tape := by
  decide +kernel

theorem prefixRead (h : Input x (post n) a b) (u v : Bool) (l : k<8) :
    read n (path x (post n) u v) k=(Cycle.current (!a,b) k).tape := by
  obtain ⟨e,q⟩ := batch a b ⟨k,l⟩
  have r := (h.start.play e (by dsimp;omega)).2
  have w : window (run x k) (post n)=
      fun i : Fin 10 => (advance k 11 (word a b)).testBit (49+i.val) := by
    funext i
    exact r.read (by dsimp;omega)
  rw [read,tape,if_pos l,time,if_pos l,path,if_pos (by omega),w]
  exact q

theorem readEight (h : Input x (post n) a b) (u v : Bool) :
    read n (path x (post n) u v) 8=(Cycle.current (choice a b u) 8).tape := by
  let d := post n
  have g (i : Int) (l : i<d+50) :
      path x d u v 63 i=Poll.sea d 74 i := by
    change switch (run x 63) (d+50) u i=_
    rw [switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
    exact h.firstBit.1 i l
  have r : path x d u v 63 (d+49)=false := by
    rw [g _ (by omega),Poll.sea,show ((d-(d+49))%533).toNat=484 by omega]
    decide +kernel
  have p : path x d u v 63 (d+47)=true := by
    rw [g _ (by omega),Poll.sea,show ((d-(d+47))%533).toNat=486 by omega]
    decide +kernel
  change eighth (path x d u v 63) d=_
  have e : path x d u v 63 (d+50)=_ := (h.probes u v).1
  rw [eighth,e,r,p]
  cases a <;> cases b <;> cases u <;> rfl

theorem readNine (h : Input x (post n) a b) (u v : Bool) :
    read n (path x (post n) u v) 9=(Cycle.current (choice a b (u ^^ v)) 9).tape := by
  let d := post n
  have g (i : Int) (l : i<d+44) :
      path x d u v 86 i=Poll.sea d 97 i := by
    change switch (run (restart x d u) 23) (d+44) v i=_
    rw [switch,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
    exact (h.secondBit u).1 i l
  have r : path x d u v 86 (d+43)=false := by
    rw [g _ (by omega),Poll.sea,show ((d-(d+43))%533).toNat=490 by omega]
    decide +kernel
  have p : path x d u v 86 (d+40)=true := by
    rw [g _ (by omega),Poll.sea,show ((d-(d+40))%533).toNat=493 by omega]
    decide +kernel
  change ninth (path x d u v 86) d=_
  have e : path x d u v 86 (d+44)=_ := (h.probes u v).2
  rw [ninth,e,r,p]
  cases a <;> cases b <;> cases u <;> cases v <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Gate.Tag
