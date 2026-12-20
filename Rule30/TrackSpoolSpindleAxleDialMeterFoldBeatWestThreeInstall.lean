import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestThreeCore

/-!
The same preamble accepts either value of the late signed mark.
Its west end converges to one 36-cell exterior for every delivery
date. It uses only the two requested starting digits.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
open Carrier (ray)
open Rule30.Transit.West
open Ruler (frame)
open Zero (Pending)
set_option maxRecDepth 6300
set_option maxHeartbeats 2600000

def target (u q : Bool) : Row := fun i => if i≤0 then tape (pulses u q) i else false
def stock (j : Int) (u q : Bool) := view (target u q) (15-(j-193))
def prepare (x : Row) (j : Int) (t : Nat) (u q : Bool) :=
  Port.mount x (stock j u q) j t
def launch (x : Row) (j : Int) (t : Nat) (u q : Bool) :=
  view (prepare x j t u q) (offset j (t+144))
def board (x : Row) (T m : Nat) (u q : Bool) :=
  launch (Guard.beam x T m Guard.sense) (site T m Guard.sense.length)
    (epoch T m Guard.sense.length) u q
def issuedAt (T m : Nat) := date T m Guard.sense.length

variable {x y : Row} {j : Int} {t n T L m : Nat} {v b u q : Bool}

theorem inlet (a : ∀i,i<15 → x i=target u q i) (v : x 15=(!b)) : Input x b u q := by
  refine ⟨fun i l=>(a i (by omega)).trans (if_pos l),?_⟩
  intro i l
  change i<15 at l
  by_cases e : i=14
  · subst i
    rw [show (1:Int)+↑(14:Nat)=15 by decide,v]
    exact (by decide : ∀z:Bool,(Gates.acc z).testBit 14=z) _
  rw [a _ (by omega),target,if_neg (by omega)]
  exact (by decide +kernel : ∀z:Bool,∀k:Fin 14,(Gates.acc z).testBit k.val=false) _
    ⟨i,by omega⟩

theorem delivered (l : ∀i,i<j-193 → frame y n i=stock j u q i)
    (e : frame y n (j-193)=(!b)) : Input (view (frame y n) (j-193-15)) b u q := by
  refine inlet ?_ ?_
  · intro i a
    rw [view,l _ (by omega),stock,view,show 15-(j-193)+(j-193-15+i)=i by omega]
  rw [view,Int.sub_add_cancel,e]

theorem receive (h : Pending x j (t+wait n v) true) (s : 12∣t)
    (a : (decide (n=0) && !v)=(!b)) (u q : Bool) :
    Input (ray (launch x j t u q) (t+144)) b u q := by
  obtain ⟨l,d⟩ := Port.release h s (stock j u q)
  have e : ray (launch x j t u q) (t+144)=view (frame (prepare x j t u q) (t+144)) (j-193-15) := by
    funext i
    rw [ray,launch,Guard.probe,view,offset,show j-193-15+2*↑(t+144:Nat)+(i-↑(t+144:Nat))-↑(t+144:Nat)=
      j-193-15+i by omega]
  rw [e]
  exact delivered l (d.trans a)

theorem issued (h : Bank.Boot x T L b) (l : 0<m) (u q : Bool) :
    3∣issuedAt T m ∧ Input (ray (board x T m u q) (issuedAt T m)) b u q := by
  obtain ⟨a,p⟩ := across h m Guard.sense (Guard.logic.1 _)
  have z : decide (m*(count Guard.sense b).toNat=0)=decide (count Guard.sense b=0) := by
    have := Guard.logic.1 b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Nat.mul_eq_zero]
    omega
  exact ⟨by unfold issuedAt date;omega,receive (Zero.pending p) a
    (by rw [z];exact Guard.logic.2 b) u q⟩

theorem supply (x : Row) (T m : Nat) (u q : Bool) :
    Agree (home (board x T m u q) T m Guard.sense.length) x 0 := by
  intro i l
  have f := (ordered T 0).2.2.2
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  rw [home,view,board,launch,view,shift,date,Int.add_neg_cancel_left,
    prepare,Port.mount,Drive.board,if_neg (by unfold site;omega),
    Guard.beam,Meter.mount,if_neg (by omega)]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Three
