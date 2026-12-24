import Rule30.BobbinLogicReturnCyclerTwinProductTail

/-! The first 98 sweeps consume any of the three supported low digits.
The quotient survives as plain unary 4s, or is erased on a zero slope.
One shared word of packets carries the fixed arithmetic script through
all three routes. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product.Tail
open Action (rep)
open Drift (Sends convert realizes flat)
open Reel (ticks)
open Calls.Tail
open Calls.Tail.Trio (Site)
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

/-- Four packets of type zero, two of type two, one each of types
three, four and five. Only the ordering varies with the high label. -/
def packet (d : Digit) : List Trio.Opcode :=
  match d.val with
  | 0 => [0,0,0,2,3,0,5,2,4]
  | 1 => [2,5,4,0,0,2,3,0,0]
  | 2 => [0,5,2,2,3,4,0,0,0]
  | 3 => [0,0,0,0,5,3,4,2,2]
  | _ => [0,0,4,0,0,2,3,5,2]

theorem sendCommon (d : Digit) (i : Site) :
    Sends (Trio.pulse i) (Trio.deploy (packet d)) (Trio.pulse i) [d] := by
  apply Trio.ready
  decide +revert +kernel

def joint (v : Tape) := v.flatMap (fun d => Trio.deploy (packet d))

theorem protect (i : Site) (v : Tape) :
    Sends (Trio.pulse i) (joint v) (Trio.pulse i) v := by
  induction v with
  | nil => exact Sends.empty _
  | cons d v ih => exact (sendCommon d i).join ih

/-- A true switch erases the entire quotient. -/
def stage (i : Site) (b : Bool) :=
  let route := if b then Trio.Branch.dropAll else [3]
  idle (98-(Trio.entering i).length-route.length) ++ route

def prefixPath (i : Site) (b : Bool) := Trio.entering i ++ stage i b
def suffixPath (i : Site) (b : Bool) := Trio.leaving i ++ stage i b
def fromChoice (i : Site) (b : Bool) := Trio.source i ++ stage i b
def toChoice (i : Site) (b : Bool) := Trio.sink i ++ stage i b ++ [4]
def outlet (i : Site) (b : Bool) := (Trio.entering i).tail ++ stage i b ++ [4]

theorem lengthPaths (i : Site) (b : Bool) :
    (prefixPath i b).length=98 ∧ (fromChoice i b).length=(flat 91).length ∧
      (flat 91).length=(toChoice i b).length := by
  decide +revert +kernel

theorem sendStage (i : Site) (b : Bool) :
    Sends (stage i b) [2] (stage i b) (if b then [] else [4]) := by
  cases b
  · exact (fixed _).thenRun (show Sends [3] [2] [3] [4] from ⟨rfl,rfl⟩)
  exact (fixed _).thenRun Trio.Branch.erase

def quota (b : Bool) (x : Nat) := if b then 0 else x

theorem retained (i : Site) (b : Bool) (x : Nat) :
    Sends (prefixPath i b) (rep Trio.unit (5*x+Trio.digit i)) (suffixPath i b)
      (Scale.unary (quota b x)) := by
  have h := (Trio.head i).thenRun (Sends.empty (stage i b))
  have k := (Trio.body i).thenRun (sendStage i b)
  rw [Nat.add_comm,rep.add,rep.mul]
  have c := h.join (Scale.copies k x)
  cases b
  · exact c
  have e : rep [] x=[] := by
    clear h k c
    induction x with
    | zero => rfl
    | succ x ih => rw [rep,ih];rfl
  simp only [Bool.true_eq,if_true,e,List.nil_append] at c
  exact c

/-- The first member of each pair is the actual slope, including zero. -/
abbrev Table := Site → Nat × Nat
def off : Nat → Bool | 0 => true | _+1 => false
def mode (d : Table) (i : Site) := off (d i).1
def delay (d : Table) (i : Site) := (d i).1 - 1
def image (d : Table) (i : Site) (x : Nat) := (d i).1*x+(d i).2

def before (d : Table) := Trio.left ++ Trio.select fun i =>
  convert (fromChoice i (mode d i)) (flat 91)
    (ticks 1 (5*(d i).2) ++ left (delay d i))
def shared (v : Tape) := joint (Drift.deposit 91 (slot (script v)))
def after (d : Table) := (Trio.select fun i =>
  convert (flat 91) (toChoice i (mode d i)) (endDelay (delay d i))) ++ Trio.right

def install (d : Table) (v : Tape) := before d ++ shared v ++ after d

theorem front (d : Table) (i : Site) :
    Sends (suffixPath i (mode d i)) (before d) (Trio.pulse i ++ flat 91)
      (ticks 1 (5*(d i).2) ++ left (delay d i)) := by
  have a := (Trio.openGate i).thenRun (Sends.empty (stage i (mode d i)))
  have k := (Trio.choose i fun j => convert (fromChoice j (mode d j)) (flat 91)
    (ticks 1 (5*(d j).2) ++ left (delay d j))).thenRun (realizes _ _ _ (lengthPaths i _).2.1)
  rw [List.append_assoc] at a
  exact a.join k

theorem middle (v : Tape) (i : Site) :
    Sends (Trio.pulse i ++ flat 91) (shared v) (Trio.pulse i ++ flat 91) (slot (script v)) :=
  (protect i _).thenRun (Drift.deposit_ok 91 _)

theorem back (d : Table) (i : Site) :
    Sends (Trio.pulse i ++ flat 91) (after d) (outlet i (mode d i)) (endDelay (delay d i)) := by
  have k := (Trio.choose i fun j => convert (flat 91) (toChoice j (mode d j))
    (endDelay (delay d j))).thenRun (realizes _ _ _ (lengthPaths i _).2.2)
  have z := (Trio.closeGate i).thenRun (Sends.empty (stage i (mode d i) ++ [4]))
  rw [List.append_assoc (Trio.pulse i)] at z
  rw [toChoice,List.append_assoc (Trio.sink i)] at k
  have h := k.join z
  rw [List.append_nil,←List.append_assoc (Trio.entering i).tail] at h
  exact h

theorem chosen (d : Table) (i : Site) (v : Tape) :
    Sends (suffixPath i (mode d i)) (install d v) (outlet i (mode d i))
      (controller (delay d i) (d i).2 v) := by
  have h := ((front d i).join (middle v i)).join (back d i)
  rw [List.append_assoc (ticks 1 _),List.append_assoc (ticks 1 _)] at h
  exact h

theorem select (d : Table) (i : Site) (x : Nat) (v : Tape) :
    turns (Trio.board (install d v) (5*x+Trio.digit i)) 98 =
      board (controller (delay d i) (d i).2 v) (quota (mode d i) x) := by
  have a := (retained i (mode d i) x).join (chosen d i v)
  have w : 0::(Trio.entering i).tail=Trio.entering i := by clear a; decide +revert
  have e : 0::outlet i (mode d i)=prefixPath i (mode d i)++[4] := by
    rw [outlet,prefixPath,←List.cons_append,←List.cons_append,w]
  have h := Scale.closes (p:=0) (q:=4) (i:=prefixPath i (mode d i))
    (a:=(Trio.board (install d v) (5*x+Trio.digit i)).ones)
    ((congrArg (List.cons 0) a.1).trans e)
  rw [(lengthPaths _ _).1] at h
  exact h.trans (congrArg (fun s => (⟨4,s⟩ : State)) a.2)

theorem productValue (d : Table) (i : Site) (x : Nat) :
    value (delay d i) (quota (mode d i) x) (d i).2=image d i x := by
  unfold value delay mode image
  cases (d i).1 with
  | zero => simp [off,quota]
  | succ n => rfl

def duration (d : Table) (i : Site) := 98 + time (delay d i)

theorem call (d : Table) (i : Site) (x : Nat) (v : Tape) :
    turns (Trio.board (install d v) (5*x+Trio.digit i)) (duration d i) =
      Trio.board v (image d i x) := by
  rw [duration,turns.add,select,operate,productValue]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product.Tail
