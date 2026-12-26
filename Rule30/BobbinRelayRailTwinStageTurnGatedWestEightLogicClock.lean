import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicEnable

/-!
A fixed 48-tick cycle. The third command selects between two data
cells. The fourth uses its output immediately. The last commands
and the entire register update are included in the return map.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Clock
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 7200000

def seven : Op := ⟨3,true⟩
def five : Op := ⟨2,true⟩

def code (i : Fin 6) : Op :=
  match i.val with
  | 0 => three
  | 1 => four
  | 2 | 3 => six
  | 4 => seven
  | _ => five

def row := Loop.row code
def data (w t : Nat) := compute (Loop.trace (Loop.ring code) 0 t) w

/-- Direct integer recurrence used to certify selected finite visits. -/
def register (w : Nat) : Nat → Nat
  | 0 => w
  | k+1 => transfer five (transfer seven (transfer six (selected (register w k))))

def pin (w t i : Nat) := Rule30.run (row w) (8*t) (0-↑t+↑i)

theorem field (w t i : Nat) : pin w t i=(data w t).testBit i :=
  (Loop.schedule code w t).2.1 i

theorem position (k : Nat) (i : Fin 6) : Loop.position (6*k+i.val)=i := by
  apply Fin.ext
  change (6*k+i.val)%6=i.val
  omega

theorem step (w k : Nat) (i : Fin 6) :
    data w (6*k+i.val+1)=transfer (code i) (data w (6*k+i.val)) := by
  rw [data,Loop.trace,Loop.compute_end,Loop.address,position]
  rfl

theorem start (w k : Nat) : data w (6*k)=register w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,show 6*k+6=6*k+5+1 from rfl]
    exact (step w k 5).trans (by
      change transfer five (data w (6*k+5))=_
      rw [show data w (6*k+5)=transfer seven (data w (6*k+4)) from step w k 4,
        show data w (6*k+4)=transfer six (data w (6*k+3)) from step w k 3,
        show data w (6*k+3)=transfer six (data w (6*k+2)) from step w k 2,
        show data w (6*k+2)=transfer four (data w (6*k+1)) from step w k 1,
        show data w (6*k+1)=transfer three (data w (6*k)) from step w k 0,ih]
      rfl)

theorem front (w k : Nat) : data w (6*k+2)=prepare (register w k) := by
  rw [show data w (6*k+2)=transfer four (data w (6*k+1)) from step w k 1,
    show data w (6*k+1)=transfer three (data w (6*k)) from step w k 0,start]
  rfl

theorem rear (w k : Nat) : data w (6*k+3)=selected (register w k) := by
  rw [show data w (6*k+3)=transfer six (data w (6*k+2)) from step w k 2,front]
  rfl

theorem answer (w k : Nat) (i : Fin 6) :
    pin w (6*k+i.val+1) 0=call (code i) (data w (6*k+i.val)%256) := by
  have p := (Loop.schedule code w (6*k+i.val)).2.2
  rw [position] at p
  exact p

theorem mux (w k : Nat) :
    pin w (6*k+3) 0=choose (pin w (6*k+2) 0) (pin w (6*k+2) 4) (pin w (6*k+2) 6) := by
  rw [show pin w (6*k+3) 0=call six (data w (6*k+2)%256) from answer w k 2,
    field,field,field,front,select]
  rfl

theorem used (w k : Nat) :
    pin w (6*k+4) 0=
      if pin w (6*k+3) 2 then nand (pin w (6*k+3) 0) (pin w (6*k+3) 5)
      else if pin w (6*k+3) 0 then !pin w (6*k+3) 3
      else !pin w (6*k+3) 7 || pin w (6*k+3) 3 || pin w (6*k+3) 5 := by
  rw [show pin w (6*k+4) 0=call six (data w (6*k+3)%256) from answer w k 3]
  simp only [field,rear,actionAt,action]

theorem enabled (w k : Nat) (e : pin w (6*k+3) 2=true) :
    pin w (6*k+4) 0=nand (pin w (6*k+3) 0) (pin w (6*k+3) 5) := by
  rw [used,if_pos e]

theorem feed (w k : Nat) (a : pin w (6*k+2) 0=true) (b : pin w (6*k+2) 4=true) :
    pin w (6*k+3) 2=true ∧ pin w (6*k+3) 0=pin w (6*k+2) 6 ∧
    pin w (6*k+4) 0=nand (pin w (6*k+2) 6) (pin w (6*k+3) 5) := by
  have e : pin w (6*k+3) 2=true := by
    rw [field,front] at a b
    rw [field,rear]
    exact activate _ a b
  have t : pin w (6*k+3) 0=pin w (6*k+2) 6 := by
    rw [mux,a,b,choose]
    cases pin w (6*k+2) 6 <;> rfl
  exact ⟨e,t,by rw [enabled w k e,t]⟩

theorem retain (u v t : Nat) (e : ∀i : Nat,pin u t i=pin v t i) : u=v :=
  (Loop.recover (Loop.ring code) 0 (Loop.ring code) 0 u v t e).2

theorem growth {w n : Nat} (h : Loop.Width w n) (k : Nat) :
    Loop.Width (register w k) (n+54*k) := by
  rw [←start,show 54*k=9*(6*k) by omega]
  exact Loop.width (Loop.ring code) 0 h _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Clock
