import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartBoard

/-!
Execution for every poll. The active bit is the next little-endian
script bit. The four-slot instruction pointer wraps without a reset.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
open Packet (Has)
open Ruler (frame)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500

def exec (s : Reg) : Nat → Reg
  | 0 => s
  | k+1 => (exec s k).next
def time (k : Nat) := 12288*k
def site (k : Nat) : Int := 6+↑(time k)
def poll (z : Row) (k : Nat) := Rule30.run z (time k)
def Running (z : Row) (s : Reg) :=
  ∀k,Has (poll z k) (site k) 51 (exec s k).seed
def command (z : Row) (j : Int) := z (j+3) || z (j+4)
def heading (z : Row) (j : Int) :=
  z (j+1) ^^ (((z (j+5) ^^ z (j+7)) && z (j+9)) ^^ (!z (j+3) && z (j+6) && z (j+2)))

theorem stages (s : Reg) (k : Nat) :
    Clocked (frame (board s) (time k)) (exec s k).script ∧
    Has (frame (board s) (time k)) 6 51 (exec s k).seed := by
  induction k with
  | zero => rw [time,Nat.mul_zero,Ruler.origin,exec];exact init s
  | succ k ih =>
    rw [show time (k+1)=time k+12288 by unfold time;omega,Ruler.add,exec]
    exact step ih.1 ih.2

theorem infinite (s : Reg) : Running (board s) s := by
  intro k i l
  have q := (stages s k).2 _ l
  rw [frame,show (6:Int)+↑i+↑(time k)=site k+↑i by unfold site;omega] at q
  exact q

theorem slots : ∀p : Script,∀i : Fin 4,
    (rotate p).val.testBit i.val=p.val.testBit ((i.val+1)%4) := by decide +kernel

theorem fetch (s : Reg) (k i : Nat) (l : i<4) :
    (exec s k).script.val.testBit i=s.script.val.testBit ((k+i)%4) := by
  induction k generalizing i with
  | zero => rw [exec,Nat.zero_add,Nat.mod_eq_of_lt l]
  | succ k ih =>
    change (rotate (exec s k).script).val.testBit i=_
    have a := slots (exec s k).script ⟨i,l⟩
    dsimp only at a
    rw [a,ih _ (by omega),show (k+(i+1)%4)%4=(k+1+i)%4 by omega]

theorem active (s : Reg) (k : Nat) :
    (exec s k).active=s.script.val.testBit (k%4) := fetch s k 0 (by decide)

theorem execAdd (s : Reg) (k r : Nat) : exec s (k+r)=exec (exec s k) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [←Nat.add_assoc,exec,ih,exec]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
