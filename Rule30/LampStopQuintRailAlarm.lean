import Rule30.LampStopQuintRailProgram
import Rule30.LampStopQuintTwinAlarm
import Rule30.LampStopBorrowDockWest

/-!
The same fixed 193-site detector for any valid mixed script. The
command pin inside any gate or counter block can be replaced. The
new branch then runs the remaining script on the same installation.
-/
namespace Rule30.LampStop.Quint.Mixed
open HiddenTile.Register (detector)
open HiddenTile.Relay (put)
open HiddenTile.Restart (Past)
open Grid.Revisit.PhaseCounter
open Grid.Revisit.ClockRail.Machine
set_option Elab.async false
set_option maxHeartbeats 2300000

def Op.tap : Op → Nat
  | .gate _ _ => 20
  | .rail _ => 6

def Op.site : Op → Int
  | .gate _ _ => 13
  | .rail _ => 7

def Op.pin : Op → Bool → Bool
  | .gate _ o,b => b ^^ o
  | .rail _,b => !b

def Op.response : Op → Bool → Bool → Bool
  | .gate t _,b,d => Twin.output t b (b ^^ d)
  | .rail v,_,d => RailPort.result v (!d)

def Op.allows : Op → Bool → Prop
  | .gate _ _,_ => True
  | .rail v,d => RailPort.Valid v (!d)

def change (x : Row) (j : Int) (a : Op) (d : Bool) :=
  put (run x a.tap) (j-a.site) d

variable {u v : Script} {x z : Row} {j : Int} {a : Op} {b d : Bool}

theorem serves (h : Fits x j (board z j (a::v) b)) :
    run x a.tap (j-a.site)=a.pin b ∧ ∀d,a.allows d →
    Fits (run (change x j a d) (a.ticks-a.tap)) (j+a.shift)
      (board z (j+a.shift) v (a.response b d)) := by
  cases a with
  | gate t o =>
    have s : j+(Op.gate t o).shift=j-28 := by rw [Op.shift];omega
    rw [board,supply,s] at h
    rw [s]
    exact ⟨(Twin.gate h).1,fun d _ => (Twin.gate h).2.2 d⟩
  | rail r =>
    have s : j+(Op.rail r).shift=RailPort.target j r := by rw [Op.shift,RailPort.target];omega
    rw [board,supply,s] at h
    rw [s]
    refine ⟨(RailPort.marker h).1,?_⟩
    intro d l
    have q := RailPort.replaced h (c:=!d) l
    rw [Bool.not_not] at q
    rw [Op.ticks,Op.tap,show RailPort.ticks r-6=11+Restart.age r by unfold RailPort.ticks;omega]
    exact q

def time (v : Script) := age v+7
def origin (p : Nat) (v : Script) := Dock.port p+8-delta v
def load (p : Nat) (v : Script) (b : Bool) :=
  board (Receiver.endcap p false) (origin p v) v b
def row (v : Script) (b : Bool) := load (time v) v b
def cutoff (v : Script) := Receiver.cap (time v)-28-4*↑(age v)

private theorem ready (v : Script) (b : Bool) :
    Fits (row v b) (origin (time v) v) (load (time v) v b) := fun _ _ => rfl

theorem exterior (g : Valid v b) :
    Past (row v b) (cutoff v) ∧
    (∀i,origin (time v) v<i → row v b i=false) ∧
    ∀c,put (row v b) (origin (time v) v-4) c=row v c := by
  have z := execute (ready v b) g
  rw [show origin (time v) v+delta v=Dock.port (time v)+8 by unfold origin;omega] at z
  refine ⟨Borrow.Landing.backwards ?_,?_,fun c=>one_site _ _ _ _ c⟩
  · intro i l
    have p := Receiver.bounded (time v)
    rw [z _ (by omega),face,if_pos (by omega)]
    exact Receiver.finite _ _ i l
  intro i l
  rw [row,load,board,face,if_neg (by omega),if_neg (by omega)]

theorem signal {m p k : Nat} (h : Fits (run x m) (origin p v) (load p v b))
    (l : k+m+time v=p) (g : Valid v b) (s : Nat) :
    detector.fires (run x s) ↔ s+k=Dock.date p ∧ eval v b=true := by
  have r := execute h g
  rw [show origin p v+delta v=Dock.port p+8 by unfold origin;omega,←run_add] at r
  have z := Receiver.release r
  have e : p-k=m+age v+7 := by unfold time at l;omega
  rw [←run_add,←e] at z
  rw [Sentry.reached (k:=k) (d:=p) (by omega) z.1,z.2]
  cases eval v b <;> simp [branch] <;> decide

theorem fires (g : Valid v b) (s : Nat) :
    detector.fires (run (row v b) s) ↔ s=Dock.date (time v) ∧ eval v b=true :=
  signal (x:=row v b) (k:=0) (m:=0) (ready v b) (by omega) g s

theorem control (g : Valid u b) (a : Op) (v : Script) :
    let w := u++a::v
    let j := origin (time w) w+delta u
    run (row w b) (age u) (j-4)=eval u b ∧
    run (row w b) (age u+a.tap) (j-a.site)=a.pin (eval u b) := by
  have z := through (ready (u++a::v) b) g
  dsimp only
  rw [run_add]
  exact ⟨input z,(serves z).1⟩

theorem intervention (g : Valid u b) (e : a.allows d)
    (l : Valid v (a.response (eval u b) d)) (s : Nat) :
    let w := u++a::v
    let j := origin (time w) w+delta u
    let y := change (run (row w b) (age u)) j a d
    detector.fires (run y s) ↔
      s+(age u+a.tap)=Dock.date (time w) ∧ eval v (a.response (eval u b) d)=true := by
  have z := through (ready (u++a::v) b) g
  have r := (serves z).2 d e
  let p := time (u++a::v)
  have q : origin p (u++a::v)+delta u+a.shift=origin p v := by
    unfold origin
    rw [delta_append,delta_cons];omega
  rw [q] at r
  have t : a.tap≤a.ticks := by cases a <;> simp [Op.tap,Op.ticks,RailPort.ticks] <;> omega
  have h : age u+a.tap+(a.ticks-a.tap)+time v=p := by
    unfold p time
    rw [age_append,age_cons];omega
  exact signal r h l s

end Rule30.LampStop.Quint.Mixed
