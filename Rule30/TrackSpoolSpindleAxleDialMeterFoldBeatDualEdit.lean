import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatDualRun
import Rule30.LampStopBorrowToggleContactOctetFlip
import Rule30.Locality

/-!
One generated pin is shared. An intervention at site 9 leaves
the controller's loaded program unchanged, reverses its input,
and at positive charge also changes every later octet step.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
open Ruler (frame)
open Packet (Has)
open Zero (Pending)
open Guard (nominal)
open LampStop.Borrow.Toggle
open HiddenTile.Relay (put)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600

def flip (x : Row) := put x 9 (!(x 9))
def trial (x : Row) (T : Nat) := flip (Rule30.run x (tick T 0))

variable {x y : Row} {j i : Int} {n T k t : Nat} {b v : Bool}

theorem support (x : Row) (i : Int) : flip x i ≠ x i ↔ i=9 := by
  by_cases l : i=9
  · subst i
    simp [flip,put]
  simp [flip,put,l]

theorem beside (x : Row) (l : i+↑t<9) : Rule30.run (flip x) t i=Rule30.run x t i := by
  apply light_cone
  intro j a e
  rw [flip,put,if_neg (by omega)]

theorem redirect (h : Has x 5 5 (five b)) : Rule30.run (flip x) 2 7=(!b) := by
  have f : Has (flip x) 5 5 (five (!b)) := by
    intro r e
    have w : ∀q : Bool, ∀k : Fin 5, (five (!q)).testBit k.val =
        if k.val=4 then !(five q).testBit k.val else (five q).testBit k.val := by decide +kernel
    have p := w b ⟨r,e⟩
    dsimp only at p
    rw [p,h _ e,flip,put]
    split
    · rename_i c
      rw [if_pos (by omega),show (5:Int)+↑r=9 by omega]
    rw [if_neg (by omega)]
  have p := Dial.advance (b:=1) f 2 (by decide) 0 (by decide)
  rw [copy,frame,show (5:Int)+↑(0:Nat)+↑(2:Nat)=7 by omega] at p
  exact p.symm

theorem Journey.five (h : Journey x y T n v) :
    Has (Rule30.run x (tick T 0)) 5 5 (Dual.five (answer n v)) := by
  have a := h.strips 0 (Nat.zero_le _)
  rw [show spot 0=5 by rfl,show packet n 0 v=Dual.five (answer n v) by
    rw [packet,high,answer,show decide (0=n)=decide (n=0) by simp [eq_comm]]
    cases decide (n=0) <;> cases v <;> rfl] at a
  exact a

theorem Journey.control (h : Journey x y T n v) :
    Contact.Landed (trial x T) y (!(answer n v)) 2 := by
  have e : date T=tick T 0+2 := by unfold date tick;omega
  refine ⟨?_,?_,redirect h.five⟩
  · intro t l p
    apply h.land.silent (tick T 0+t) (by omega)
    rw [run_add,Probe.fires]
    intro i
    have g := (Probe.fires _).mp p i
    rw [trial,beside _ (by omega)] at g
    exact g
  intro i l
  rw [trial,beside _ (by omega),←run_add,←e]
  exact h.land.west _ l

theorem transform (x y : Row) (j : Int) (T : Nat) :
    trial (entry x y j T) T =
    view (Guard.Octet.intervene (interior x y j T) (Guard.edge j T) 0 0)
      (Guard.edge j T-58) := by
  funext i
  have u (r : Int) : Rule30.run (entry x y j T) (tick T 0) r =
      Rule30.run (interior x y j T) (Guard.Octet.observation 0) (Guard.edge j T-58+r) := by
    rw [tick,Nat.mul_zero,Nat.add_zero,sample,frame,
      show Guard.edge j T-197+(r+139-↑(144:Nat))+↑(144:Nat)=Guard.edge j T-58+r by omega]
    rfl
  have z : Guard.Octet.cell (Guard.edge j T+↑(Guard.Octet.observation 0)) 0=
      Guard.edge j T-58+9 := by
    unfold Guard.Octet.cell Guard.Octet.observation; simp; omega
  rw [trial,flip,put,view,Guard.Octet.intervene,Guard.Octet.toggle,put,z,u,u]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
