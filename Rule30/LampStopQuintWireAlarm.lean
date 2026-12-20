import Rule30.LampStopQuintWireWest

/-!
A finite chain of autonomously generated and consumed instruction
bits reports its answer once through the fixed all-ticks detector.
The same receiver handles an intervention on any generated command.
-/
namespace Rule30.LampStop.Quint.Wire.Alarm
open HiddenTile.Restart (Past)
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter
set_option Elab.async false
set_option maxHeartbeats 1600000

def time (n : Nat) := 522*n+7
def origin (d n : Nat) := Dock.port d+8+208*↑n
def cutoff (d n : Nat) := Receiver.cap d-28-2088*↑n
def load (d : Nat) (v : List Job) (b : Bool) :=
  field (Receiver.endcap d false) (origin d v.length) v b
def row (v : List Job) (b : Bool) := load (time v.length) v b

variable {x : Row} {d k : Nat} {b : Bool} {a : Job} {u v : List Job}

theorem signal (h : Fits x (origin d v.length) (load d v b))
    (l : k+time v.length=d) (t : Nat) :
    detector.fires (run x t) ↔ t+k=Dock.date d ∧ eval v b=true := by
  rw [load] at h
  have r := final h
  rw [show origin d v.length-208*↑v.length=Dock.port d+8 by unfold origin;omega] at r
  have z := Receiver.release r
  have e : d-k=522*v.length+7 := by unfold time at l;omega
  rw [←run_add,←e] at z
  rw [Sentry.reached (k:=k) (d:=d) (by omega) z.1,z.2]
  cases eval v b <;> simp [branch] <;> decide

theorem fires (v : List Job) (b : Bool) (t : Nat) :
    detector.fires (run (row v b) t) ↔ t=Dock.date (time v.length) ∧ eval v b=true :=
  signal (x:=row v b) (b:=b) (v:=v) (d:=time v.length) (k:=0)
    (fun _ _ => rfl) (by omega) t

theorem before (v : List Job) (b : Bool) :
    Fits (row v b) (origin (time v.length) v.length)
      (field (Receiver.endcap (time v.length) false) (origin (time v.length) v.length) v b) :=
  fun _ _ => rfl

theorem changed (u v : List Job) (a : Job) (b e : Bool) (t : Nat) :
    let d := time (u ++ a :: v).length
    let j := origin d (u ++ a :: v).length
    let x := row (u ++ a :: v) b
    run x (522*u.length+42) (j-208*↑u.length-30)=(eval u b ^^ a.operand) ∧
    (detector.fires (run (forced x j u.length e) t) ↔
      t+(522*u.length+42)=Dock.date d ∧ eval v (response a.table (eval u b) e)=true) := by
  have q := before (u ++ a :: v) b
  dsimp only
  refine ⟨(command q).2,?_⟩
  have a' := redirect q e
  let d := time (u ++ a :: v).length
  have p : origin d (u ++ a :: v).length-208*↑u.length-208=origin d v.length := by
    rw [List.length_append,List.length_cons]
    unfold origin;omega
  rw [p] at a'
  -- From the edit through the end of this command there are 480
  -- ticks. Apply the fixed detector directly to the edited row.
  have r := final a'
  rw [show origin d v.length-208*↑v.length=Dock.port d+8 by unfold origin;omega,
    ←run_add] at r
  have z := Receiver.release r
  have k : 522*u.length+42≤d := by
    unfold d time;rw [List.length_append,List.length_cons];omega
  have l : d-(522*u.length+42)=480+522*v.length+7 := by
    unfold d time;rw [List.length_append,List.length_cons];omega
  rw [←run_add,←l] at z
  rw [Sentry.reached k z.1,z.2]
  cases eval v (response a.table (eval u b) e) <;> simp [branch,d] <;> decide

theorem exterior (v : List Job) (b : Bool) :
    Past (row v b) (cutoff (time v.length) v.length) ∧
    (∀i,origin (time v.length) v.length<i → row v b i=false) ∧
    ∀r i,i<origin (time v.length) v.length-13 → row v b i=row v r i := by
  let d := time v.length
  have q := Receiver.bounded d
  have g : Receiver.cap d-28≤origin d v.length-208*↑v.length-13 := by unfold origin;omega
  refine ⟨?_,?_,?_⟩
  · have p := west (Receiver.finite d false) _ _ g
    intro i l
    change i<Receiver.cap d-28-2088*↑v.length at l
    change field _ (origin d v.length) _ _ i=_
    rw [field,face,if_pos (by omega)]
    exact p i l
  · intro i l
    rw [row,load,field,face,if_neg (by omega),if_neg (by omega)]
  intro r i l
  rw [row,row,load,load,field,field,face,face,if_pos l,if_pos l]

end Rule30.LampStop.Quint.Wire.Alarm
