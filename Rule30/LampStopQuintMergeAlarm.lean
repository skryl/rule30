import Rule30.LampStopQuintMergeRun
import Rule30.LampStopQuintReceiver

/-!
The register with erasure reports to the same 193-site detector.
The installer uses the length, the program and a fixed polarity.
-/
namespace Rule30.LampStop.Quint.Merge.Alarm
open HiddenTile.Restart (Past)
open HiddenTile.Register (detector)
open Grid.Revisit.PhaseCounter
set_option Elab.async false
set_option maxHeartbeats 1400000

def time (n : Nat) := 30*n+7
def port (d n : Nat) := Dock.port d+8+12*↑n
def cutoff (d n : Nat) := Receiver.cap d-28-120*↑n
def board (d : Nat) (c : Bool) (v : List Op) (s : State) :=
  load (Receiver.endcap d c) (port d v.length) v s

def row (v : List Op) (s : State) (c : Bool) := board (time v.length) c v s

variable {x : Row} {d k : Nat} {c b : Bool} {u v : List Op} {s : State}

theorem run_prefix (h : Fits x (port d (u ++ v).length) (board d c (u ++ v) s)) :
    Fits (run x (30*u.length)) (port d v.length) (board d c v (eval u s)) := by
  rw [board] at h
  have z := travel h
  rw [show port d (u ++ v).length-12*↑u.length=port d v.length by
    unfold port;rw [List.length_append];omega] at z
  exact z

theorem signal (h : Fits x (port d v.length) (board d c v s))
    (l : k+time v.length=d) (t : Nat) :
    detector.fires (run x t) ↔ t+k=Dock.date d ∧ decide (eval v s=3)=c := by
  have h' : Fits x (port d (v ++ []).length) (board d c (v ++ []) s) := by
    rw [List.append_nil];exact h
  have r := run_prefix h'
  rw [board,load,supply,show port d [].length=Dock.port d+8 by simp [port]] at r
  have b := Receiver.release r
  have e : d-k=30*v.length+7 := by unfold time at l;omega
  rw [←run_add,←e] at b
  rw [Sentry.reached (k:=k) (d:=d) (by omega) b.1,b.2]
  cases c <;> cases decide (eval v s=3) <;> simp

theorem fires (v : List Op) (s : State) (c : Bool) (t : Nat) :
    detector.fires (run (row v s c) t) ↔
      t=Dock.date (time v.length) ∧ decide (eval v s=3)=c :=
  signal (x:=row v s c) (s:=s) (c:=c) (v:=v) (d:=time v.length) (k:=0)
    (fun _ _ => rfl) (by omega) t

theorem accepts (v : List Op) (s : State) (t : Nat) :
    detector.fires (run (row (v ++ [.perm .p]) s true) t) ↔
      t=Dock.date (time (v.length+1)) ∧ eval v s=0 := by
  have q : ∀s : State,decide (eval [.perm .p] s=3)=true ↔ s=0 := by decide +kernel
  rw [fires,List.length_append,eval_append,q]
  rfl

theorem exterior (v : List Op) (s : State) (c : Bool) :
    Past (row v s c) (cutoff (time v.length) v.length) ∧
    (∀i,port (time v.length) v.length<i → row v s c i=false) ∧
    ∀r i,i<port (time v.length) v.length-13 → row v s c i=row v r c i := by
  let d := time v.length
  have q := Receiver.bounded d
  have z : Receiver.cap d-28≤port d v.length-13-12*↑v.length := by unfold port;omega
  refine ⟨?_,?_,?_⟩
  · have b := west (Receiver.finite d c) _ _ z
    intro i l
    change i<Receiver.cap d-28-120*↑v.length at l
    change load _ (port d v.length) _ _ i=_
    rw [load,face,if_pos (by omega)]
    exact b i l
  · intro i l
    rw [row,board,load,face,if_neg (by omega),if_neg (by omega)]
  intro r i l
  rw [row,row,board,board,load,load,face,face,if_pos l,if_pos l]

end Rule30.LampStop.Quint.Merge.Alarm
