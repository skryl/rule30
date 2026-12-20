import Rule30.BobbinLogicReturnCallsBus

/-!
A shared thirteen-sweep dispatcher for a zero bit, a one bit or an
end marker. Each history preserves the same passive storage unit.
These are open paths. Producing all three from one running queue
is an additional obligation.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Triple
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

abbrev Mode := Option Bool

def first : Mode → Tape
  | some false => [0,0,1,0,0,1]
  | some true => [1,0,0,0,0,1]
  | none => [4,1,4,0,0,0]

def shared (shift : Bool) : Tape :=
  if shift then [1,1,2,1,1,1,2,1,1,1,1,0,1,2,2,1,1,1,1,0,1,1,1,2,2,1,1,2,2,1,1,1,1,0,1,2,2,2,1,1,1,2,2,1,2,1,1,1,1,2,2,2,2,1,1,1,1,0,1,2,1,1,1,1,0,2,2,2,1,2,2,2,1,1,1]
  else [1,1,2,1,1,1,2,1,1,1,1,0,0,1,1,1,2,2,1,1,2,2,1,1,1,1,0,1,2,2,2,1,1,1,2,2,0,2,2,1,1,1,1,0,1,2,2,1,1,1]

def terminal : Digit → Tape
  | ⟨0,_⟩ => [1,1,2,1,1,1,2,1,1,1,1,0,0,1,1,1,2,2,1,1,2,2,1,1,1,1,0,1,2,2,2,2,1,1,0,1,2,2,2,1,1,1,1,0,1,2,2,1,1,1]
  | ⟨1,_⟩ => [1,1,2,1,1,1,2,2,1,1,2,1,1,1,0,1,0,1,2,2,2,1,1,1,2,2,2,2,1,1,2,2,1,1,2,1,1,1,1,0,1,2,2,2,1,1,1,2,2,1,1,1,1,0,0,2,2,2,1,2,2,2,1,1,1]
  | ⟨2,_⟩ => [1,1,2,1,1,1,2,2,1,1,2,2,1,0,1,1,1,0,1,2,2,1,1,1,2,2,2,1,1,2,1,1,1,1,0,1,2,2,2,2,1,1,1,1,2,0,1,2,2,2,1,1,1,1,0,2,2,2,1,2,2,2,1,1,1]
  | ⟨3,_⟩ => [1,1,2,1,1,1,2,2,1,1,2,2,1,0,1,2,1,1,0,1,2,2,1,1,1,2,2,2,1,1,2,2,2,2,1,1,1,1,0,1,2,2,2,2,1,1,1,1,0,0,2,2,2,1,2,2,2,1,1,1]
  | _ => [1,1,2,1,1,1,2,1,1,1,1,0,1,2,2,2,1,1,1,1,0,1,1,1,2,2,1,1,2,2,1,1,1,1,0,1,2,1,1,1,1,0,1,1,1,1,2,2,1,1,1,1,0,1,2,2,1,1,2,2,2,2,1,1,1,2,2,1,1,1]

theorem data (b t : Bool) :
    Sends (first (some b)) (shared t) (first (some b)) [if t then 3 else 1] := by
  apply Reel.sound
  cases b <;> cases t <;> decide +kernel

theorem erased (t : Bool) :
    Sends (first none) (shared t) (first none) [] := by
  apply Reel.sound
  cases t <;> decide +kernel

theorem atEnd (i : Digit) :
    Sends (first none) (terminal i) (first none) [i] := by
  apply Reel.sound
  decide +revert +kernel

theorem passed (b : Bool) (i : Digit) :
    Sends (first (some b)) (terminal i) (first (some b)) [] := by
  apply Reel.sound
  cases b <;> decide +revert +kernel

def moves (i : Digit) := Drift.shifts (distance 1 (i+3)) ++ [1] ++ Drift.shifts (distance (i+3) 1)

theorem move (i : Digit) : Sends [1] (moves i) [1] [i] := by
  unfold Sends
  decide +revert +kernel

def lift (i : Digit) := (moves i).flatMap fun d => shared (d==3)
def openAt (m : Mode) := first m ++ [1]

theorem both (b : Bool) (i : Digit) :
    Sends (openAt (some b)) (lift i) (openAt (some b)) [i] := by
  have z : Sends (first (some b)) (lift i) (first (some b)) (moves i) := by
    have a := Race.encode (f:=fun d => shared (d==3))
      (u:=fun d => [if d==3 then 3 else 1]) (fun d => data b (d==3)) (moves i)
    rw [show (moves i).flatMap (fun d => [if d==3 then (3:Digit) else 1])=moves i by
      clear a; decide +revert +kernel] at a
    exact a
  exact z.thenRun (move i)

theorem hidden (i : Digit) : Sends (openAt none) (lift i) (openAt none) [] := by
  have a := Race.erased (f:=fun d => shared (d==3)) (fun d => erased (d==3)) (moves i)
  exact a.thenRun (Sends.empty _)

def rest (m : Mode) := Memory.pulse (m.getD true)
def path (m : Mode) := openAt m ++ rest m

theorem through (m : Mode) : Sends (path m) [2] (path m) [2] := by
  cases m with
  | none => exact ⟨rfl,rfl⟩
  | some b => cases b <;> exact ⟨rfl,rfl⟩

def dataCode (f : Mode → Tape) := (Memory.pair (fun b => f (some b))).flatMap lift
def endCode (f : Mode → Tape) :=
  (Drift.convert ([1]++rest none) ([1]++rest none) (f none)).flatMap terminal
def dispatch (f : Mode → Tape) := dataCode f ++ endCode f

theorem choose (m : Mode) (f : Mode → Tape) :
    Sends (path m) (dispatch f) (path m) (f m) := by
  cases m with
  | none =>
    have a := (Race.erased hidden (Memory.pair (fun b => f (some b)))).thenRun
      (Sends.empty (rest none))
    have z : Sends (first none) (endCode f) (first none)
        (Drift.convert ([1]++rest none) ([1]++rest none) (f none)) := by
      simpa [endCode] using
        Race.encode (u:=fun i => [i]) atEnd (Drift.convert ([1]++rest none) ([1]++rest none) (f none))
    have r := z.thenRun (Drift.realizes _ _ _ rfl)
    rw [←List.append_assoc] at r
    exact a.join r
  | some b =>
    have a : Sends (openAt (some b)) (dataCode f) (openAt (some b))
        (Memory.pair fun d => f (some d)) := by
      simpa [dataCode] using
        Race.encode (u:=fun i => [i]) (both b) (Memory.pair fun d => f (some d))
    have y := a.thenRun (Memory.choose b fun d => f (some d))
    have z := (Race.erased (passed b)
      (Drift.convert ([1]++rest none) ([1]++rest none) (f none))).thenRun
      (Sends.empty ([1]++rest (some b)))
    rw [←List.append_assoc] at z
    have r := y.join z
    rw [List.append_nil] at r
    exact r

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Triple
