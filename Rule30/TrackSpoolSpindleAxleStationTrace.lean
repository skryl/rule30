import Rule30.TrackSpoolSpindleAxleStation

/-!
Check the clock and the terminal contact in moving strips. Only
16 incoming trit cells and 20 idle cells are used at contact.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Station
open HiddenTile (Strip)
open Quotient.Delay.Select (advance steps)
open Ruler (frame background)
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500

def idle (t : Nat) := (advance three (t%12)).testBit (((7:Int)-↑t)%20).toNat
def word (b : Bool) := 2^20*Packet.trit.state (Ruler.pulse b)+Weighted.code Weighted.pad
def strike (b : Bool) (i : Nat) := (advance (word b) i).testBit (19-i)

theorem quiet : ∀t : Fin 60,
    ¬(idle t.val=false ∧ idle (t.val+1)=true ∧ idle (t.val+2)=false ∧ idle (t.val+3)=false) := by
  decide +kernel

theorem ordinary (t : Nat) : run clock t 0=idle t := by
  rw [clock,moved,Int.add_zero]
  let j := (7:Int)-↑t
  let k := j/20
  let i := (j%20).toNat
  have h := steps (tile k) (t%12) i (by unfold i;omega)
  have g : frame background t=frame background (t%12) := by
    calc
    _ = frame background (12*(t/12)+t%12) := congrArg (frame background) (by omega)
    _ = _ := by rw [Ruler.add,Ruler.steady]
  rw [←g,show 20*k+↑i=j by unfold k i;omega,frame,show j+↑t=7 by unfold j;omega] at h
  exact h

theorem cycle (t i : Nat) : idle (t+i)=idle (t%60+i) := by
  unfold idle
  rw [show (t+i)%12=(t%60+i)%12 by omega,
    show ((7:Int)-↑(t+i:Nat))%20=(7-↑(t%60+i:Nat))%20 by omega]

theorem silent (t : Nat) : ¬hit clock t := by
  rw [hit,ordinary,ordinary,ordinary,ordinary,cycle t 3,cycle t 2,cycle t 1,
    show idle t=idle (t%60) from cycle t 0]
  exact quiet ⟨_,by omega⟩

variable {x : Row} {L T n : Nat} {b : Bool}

theorem precise (h : Launch x 0 L b) (s : Nat) :
    Strip (frame x (12*s)) (-20*↑s-20) 36 (word b) := by
  have a := Ruler.advance h.1 s
  have p : Strip (frame x (12*s)) (-20*↑s-20) 20 (Weighted.code Weighted.pad) := by
    intro i l
    rw [frame,show -20*↑s-20+↑i+↑(12*s:Nat)=
        (0:Int)+↑(12*s:Nat)-20*↑s-20*(↑(0:Nat)+1)+↑i by omega]
    exact (a.tape 0 i l).symm
  have q : Strip (frame x (12*s)) (-20*↑s) 16 (Packet.trit.state (Ruler.pulse b)) := by
    intro i l
    rw [frame,show -20*↑s+↑i+↑(12*s:Nat)=(0:Int)+↑(12*s:Nat)-20*↑s+↑i by omega]
    exact (a.reg i l).symm
  exact HiddenTile.Pace.join p q (by decide)

theorem sample (g : Beats T) (h : Launch (frame x T) 0 L b) (n i : Nat) (l : i≤10) :
    run (seat x T n) (T+12*stepsTo T n+i) 0=strike b i := by
  have a := steps (precise h (stepsTo T n)) i (19-i) (by omega)
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc,frame,
    show -20*↑(stepsTo T n)-20+↑(19-i:Nat)+↑(T+12*stepsTo T n+i:Nat)=point T n
      by rw [location g];omega] at a
  rw [seat,moved,Int.add_zero]
  exact a

theorem lit (g : Beats T) (h : Launch (frame x T) 0 L true) (n : Nat) :
    run (seat x T n) (cutoff T n) 0=true := by
  rw [cutoff,sample g h n 10 (by decide)]
  decide

theorem alarm (g : Beats T) (h : Launch (frame x T) 0 L false) (n : Nat) :
    hit (seat x T n) (cutoff T n-3) := by
  rw [hit,cutoff,show T+12*stepsTo T n+10-3=T+12*stepsTo T n+7 by omega,
    Nat.add_assoc _ 7 1,Nat.add_assoc _ 7 2,Nat.add_assoc _ 7 3,
    sample g h _ _ (by decide),sample g h _ _ (by decide),
    sample g h _ _ (by decide),sample g h _ _ (by decide)]
  decide

end Rule30.TrackSpool.Spindle.Axle.Station
