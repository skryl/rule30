import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchGate

/-! A fixed 16-command, 128-tick operation repeated indefinitely.
Pin 3 holds the register. At tick 48 the previous register bit
and two live eastern cells are the three inputs. At tick 64 pin 5
holds the new result. At tick 128 that result is register pin 3. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch
open Bands
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 32000000

def code (i : Fin 16) : Op :=
  match i.val with
  | 0 | 2 | 5 => two
  | 1 => seven
  | 3 | 4 => zero
  | 6 | 8 | 10 | 12 | 14 => three
  | _ => six

def row := Loop.row code
def data (w t : Nat) := compute (Loop.trace (Loop.ring code) 0 t) w
def pin (w t i : Nat) := Rule30.run (row w) (8*t) (0-↑t+↑i)
def armed (w : Nat) := (state (w.testBit 3)).Holds w

def register (w : Nat) : Nat → Nat
  | 0 => w
  | k+1 => run (register w k)

theorem field (w t i : Nat) : pin w t i=(data w t).testBit i :=
  (Loop.schedule code w t).2.1 i

theorem position (k : Nat) (i : Fin 16) : Loop.position (16*k+i.val)=i := by
  apply Fin.ext
  change (16*k+i.val)%16=i.val
  omega

theorem step (w k : Nat) (i : Fin 16) :
    data w (16*k+i.val+1)=transfer (code i) (data w (16*k+i.val)) := by
  rw [data,Loop.trace,Loop.compute_end,Loop.address,position]
  rfl

theorem sampled (w k : Nat) : data w (16*k+6)=sample (data w (16*k)) := by
  rw [show data w (16*k+6)=transfer two (data w (16*k+5)) from step w k 5,
    show data w (16*k+5)=transfer zero (data w (16*k+4)) from step w k 4,
    show data w (16*k+4)=transfer zero (data w (16*k+3)) from step w k 3,
    show data w (16*k+3)=transfer two (data w (16*k+2)) from step w k 2,
    show data w (16*k+2)=transfer seven (data w (16*k+1)) from step w k 1,
    show data w (16*k+1)=transfer two (data w (16*k)) from step w k 0]
  rfl

theorem written (w k : Nat) : data w (16*k+8)=round (data w (16*k+6)) := by
  rw [show data w (16*k+8)=transfer six (data w (16*k+7)) from step w k 7,
    show data w (16*k+7)=transfer three (data w (16*k+6)) from step w k 6]
  rfl

theorem returned (w k : Nat) : data w (16*k+16)=compute back (data w (16*k+6)) := by
  rw [show data w (16*k+16)=transfer six (data w (16*k+15)) from step w k 15,
    show data w (16*k+15)=transfer three (data w (16*k+14)) from step w k 14,
    show data w (16*k+14)=transfer six (data w (16*k+13)) from step w k 13,
    show data w (16*k+13)=transfer three (data w (16*k+12)) from step w k 12,
    show data w (16*k+12)=transfer six (data w (16*k+11)) from step w k 11,
    show data w (16*k+11)=transfer three (data w (16*k+10)) from step w k 10,
    show data w (16*k+10)=transfer six (data w (16*k+9)) from step w k 9,
    show data w (16*k+9)=transfer three (data w (16*k+8)) from step w k 8,
    show data w (16*k+8)=transfer six (data w (16*k+7)) from step w k 7,
    show data w (16*k+7)=transfer three (data w (16*k+6)) from step w k 6]
  rfl

theorem boundary (w k : Nat) : data w (16*k)=register w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,returned,sampled,ih]
    rfl

theorem live {w : Nat} (h : armed w) (k : Nat) : armed (register w k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have f := (gate ih).2.2
    rw [register,armed,visible f]
    exact f

theorem autonomous {w : Nat} (h : armed w) (k : Nat) :
    let t := 16*k
    pin w (t+6) 0=pin w t 3 ∧
    pin w (t+8) 5=action (pin w (t+6) 0) (pin w (t+6) 8) (pin w (t+6) 11) ∧
    pin w (16*(k+1)) 3=pin w (t+8) 5 := by
  have e := gate (live h k)
  dsimp only
  simp only [field,written,sampled,boundary,register]
  exact ⟨e.1,e.2.1,(visible e.2.2).trans e.2.1.symm⟩

theorem direct {w : Nat} (h : armed w) (k : Nat) :
    let x := row w
    let t := 128*k
    let p : Int := 3-16*↑k
    Rule30.run x (t+48) (p-9)=Rule30.run x t p ∧
    Rule30.run x (t+64) (p-6)=
      (!Rule30.run x t p && (Rule30.run x (t+48) (p-1) || Rule30.run x (t+48) (p+2))) ∧
    Rule30.run x (t+128) (p-16)=Rule30.run x (t+64) (p-6) := by
  have e := autonomous h k
  dsimp only [pin,action] at e
  dsimp only
  rw [show 128*k=8*(16*k) by omega,
      show 8*(16*k)+48=8*(16*k+6) by omega,show 8*(16*k)+64=8*(16*k+8) by omega,
      show 8*(16*k)+128=8*(16*(k+1)) by omega,
      show (3:Int)-16*↑k-9=0-↑(16*k+6:Nat)+↑(0:Nat) by omega,
      show (3:Int)-16*↑k-6=0-↑(16*k+8:Nat)+↑(5:Nat) by omega,
      show (3:Int)-16*↑k-1=0-↑(16*k+6:Nat)+↑(8:Nat) by omega,
      show (3:Int)-16*↑k+2=0-↑(16*k+6:Nat)+↑(11:Nat) by omega,
      show (3:Int)-16*↑k-16=0-↑(16*(k+1):Nat)+↑(3:Nat) by omega,
      show (3:Int)-16*↑k=0-↑(16*k:Nat)+↑(3:Nat) by omega,←e.1]
  exact ⟨rfl,e.2⟩

theorem growth {w n : Nat} (h : Loop.Width w n) (k : Nat) :
    Loop.Width (register w k) (n+144*k) := by
  rw [←boundary,show 144*k=9*(16*k) by omega]
  exact Loop.width (Loop.ring code) 0 h _

theorem retained (w y t : Nat) (e : ∀i : Nat,pin w t i=pin y t i) : w=y :=
  (Loop.recover (Loop.ring code) 0 (Loop.ring code) 0 w y t e).2


end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch
