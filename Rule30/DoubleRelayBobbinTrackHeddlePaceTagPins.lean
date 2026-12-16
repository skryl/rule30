import Rule30.DoubleRelayBobbinTrackHeddlePaceTagRead
import Rule30.DoubleRelayBobbinTrackHeddlePaceWrite

/-! Physical commands on both passes. The six original heads have a common schedule for all inputs. Each later appendant is read at its true FIFO rank. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace.Tag
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 2500000

open Packet (evolve)
def tick (k : Nat) := 3*(k/2)+k%2
def base (k : Nat) := if k<2 then 9 else if k<4 then 14 else if k=4 then 20 else 19
def pin (k : Nat) : Int := 2+↑(tick k)+↑(base k)
def command (x : Row) (k : Nat) :=
  if k<6 then run x (tick k) (pin k) else raw x (k-6)

variable (east : Row) (v : Data)

theorem serial (k : Nat) (l : k<6) :
    head v k=some (run (board east v) (tick k) (pin k)) := by
  have g : ∀a b c : Bool,∀r : Fin 6,let w := digits a b c
      head w r.val=some ((evolve (payload w) (tick r.val)).testBit (base r.val)) := by
    decide +kernel
  have e := g (v 0) (v 1) (v 2) ⟨k,l⟩
  rw [unpack] at e
  have m := (Settle.launched 104 (payload v) east).2.after (m:=32) (tick k)
    (by unfold tick;omega)
  exact e.trans (congrArg some (m (base k) (by unfold base;repeat' first | omega | split)))

theorem both (k : Nat) (l : k<6+turn v 3) :
    head v k=some (command (board east v) k) := by
  rw [command]
  split
  · exact serial east v k (by omega)
  simpa only [Nat.add_sub_of_le (by omega : 6≤k)] using complete east v (k-6) (by omega)

def time (k : Nat) := if k<6 then tick k else atTick (k-6)
theorem ordered {i j : Nat} (h : i<j) : time i<time j := by
  unfold time tick atTick
  repeat' first | omega | split

theorem delivery (j : Fin 3) (i : Nat) (l : i<gap (v j)) :
    let x := board east v
    let s := writer v j
    let k := CTS.frontier (CTS.initial program (seed v)) s+i
    command x s=true ∧ time s<time k ∧
    time k=date v j.val+20+11*i ∧
    (write v s)[i]?=some (run x (time k) 5) ∧
    head v k=some (run x (time k) 5) := by
  intro x s k
  obtain ⟨_,_,_,a,p,f⟩ := pairs v j
  have l1 : s<6 := by unfold s writer;split <;> omega
  have l2 : k=6+turn v j.val+i := by unfold k s;rw [f];rfl
  have l3 : k<6+turn v 3 := by
    have m := mono v (show j.val+1≤3 by omega)
    rw [next] at m
    omega
  have e : head v k=some (run x (time k) 5) := by
    rw [both east v k l3,time,if_neg (by omega),command,if_neg (by omega)]
    rfl
  refine ⟨Option.some.inj ((both east v s (by omega)).symm.trans a),ordered (by omega),?_,?_,e⟩
  · rw [time,if_neg (by omega),atTick,date];omega
  rw [←e,l2,←p.symm]
  exact (heads v j i l).1.symm

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Pace.Tag
