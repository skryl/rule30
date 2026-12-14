import Rule30.Crossing.EchoPulse

/-!
One instruction selects whether the new stream alternates. Its time
and width equal one ordinary terminal step. The next two steps turn
an incoming six-cell packet into the full fourteen-cell code.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo
open Packet Plan.Packed Routing Strip

def enter (c : Bool) : Op := ⟨15,24,if c then 0x281147 else 0x69785b,0⟩
def input (c : Bool) := (enter c).load ground

def In (x : Row) (c b : Bool) := Same x (input c) 0 ∧ Switch.bank x true b

private def cuts := [true,true,true,true,true]
private def extra (c b : Bool) :=
  if c then (if b then [true,false,false,true,true,false,true] else
    [false,false,true,true,true,false,true]) else cuts
private def n (c b : Bool) := if c then (if b then 9 else 10) else (if b then 10 else 12)
private def m (c b : Bool) := if c then (if b then 11 else 12) else 16
private def firstCode (c b : Bool) :=
  if c then (if b then 0x17e else 0x07e) else (if b then 0x2af else 0x36f)
private def nextCode (c b : Bool) :=
  if c then (if b then 0x05be else 0x02fe) else (if b then 0x786f else 0xe86f)

theorem safe (c : Bool) : Protected (enter c) :=
  protects (bs:=cuts) (by rfl) (by cases c <;> decide +kernel)

variable {x : Row} {c b : Bool}

theorem consume (h : Same x (input c) 0) :
    (enter c).Present x ∧ Same (shift x 1) ground 0 := by
  obtain ⟨p,a⟩ := Banks.loaded (safe c) ground
  have z := Op.Present.other p h
  refine ⟨z,?_⟩
  have m : shift x 1 = (enter c).turn x := by rw [shift,Connect.turn_eq];rfl
  rw [m]
  exact fun i hi => (safe c z h i hi).trans (a i hi)

theorem initial (c : Bool) : Same (input c) ground (stop 1) := by
  have a := (consume (x:=input c) (c:=c) (fun _ _ => rfl)).2
  have q (j : Nat) : Same (shift (input c) (j+1)) ground 0 := by
    induction j with
    | zero => exact a
    | succ j ih => rw [shifted];exact turn ih
  exact shield (n:=0) (fun i hi =>
    (show Same (stage (input c) 3) ground 0 from q 9) i (by unfold stop at hi;omega))

theorem In.ready (h : In x c b) : Ready (shift x 3) c b := by
  have p := consume h.1
  let y := shift x 1
  have a : Has y 0 (n c b) (firstCode c b) := by
    have e : y = atSite (front x 15) (-((enter c).width:Int)) := rfl
    rw [e]
    exact moved p.1 h.2 (t:=15) (bs:=cuts) (by decide)
      (by cases c <;> cases b <;> decide +kernel)
  have q := turn p.2
  have z : Has (terminal.turn y) 0 (m c b) (nextCode c b) := by
    rw [Connect.turn_eq]
    exact moved (present p.2) a (bs:=cuts) (by decide)
      (by cases c <;> cases b <;> decide +kernel)
  have e : shift x 3 = terminal.turn (terminal.turn y) := by
    rw [show 3=1+1+1 by decide,shifted,shifted]
  rw [e]
  refine ⟨turn q,?_⟩
  rw [Connect.turn_eq]
  exact moved (present q) z (bs:=extra c b)
    (by cases c <;> cases b <;> decide) (by cases c <;> cases b <;> decide +kernel)

theorem In.later (h : In x c b) (j : Nat) : Ready (shift x (3+j)) c (track c b j) := by
  induction j with
  | zero => exact h.ready
  | succ j ih => rw [←Nat.add_assoc,shifted,track];exact ih.step

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo
