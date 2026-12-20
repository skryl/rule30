import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalPeriod
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalSilence

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A literal preparation with the read site at zero. Every finite
count changes only a finite part of the eastern wind. The entire
west half-line, including the launcher, is common to all inputs.
-/

namespace Field.Crystal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}
open Rule30.Grid.Revisit.Visit
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet

variable {y : Row} {b : Bool}
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (trit)

def background (z : Int) :=
  if z≤177 then load stock (177-z).toNat else Three.wind 4 (z-177)

def board (i : Nat) (b : Bool) (z : Int) :=
  if 177<z ∧ z≤177+↑(port i b) then
    start i b (load stock) (177+↑(port i b)-z).toNat
  else background z

def aligned (y : Row) : Row := fun z => y (z+179)

theorem patch (i : Nat) (b : Bool) (z : Int) (l : z≤177 ∨ 177+↑(port i b)<z) :
    board i b z=background z := if_neg (by omega)

theorem westSide (z : Int) (l : z≤ -540) : background (z-656)=background z := by
  obtain ⟨j,d⟩ := Nat.exists_eq_add_of_le (by omega : 717≤(177-z).toNat)
  rw [background,background,if_pos (by omega),if_pos (by omega),d,
    show (177-(z-656)).toNat=717+j+656 by omega,west]

theorem eastSide (z : Int) (l : 177<z) : background (z+20)=background z := by
  rw [background,background,if_neg (by omega),if_neg (by omega),
    Three.wind,Three.wind,Three.phaseBit,Three.phaseBit,
    show (z+20-177-1).toNat%20=(z-177-1).toNat%20 by omega]

theorem followingSide (h : ∀z≤177,y z=background z) :
    drop (Three.western (aligned y)) 2=load stock := by
  funext i
  rw [drop,Three.western,aligned,h _ (by omega),background,if_pos (by omega),
    show (177-(-↑(2+i:Nat)+179):Int).toNat=i by omega]

theorem visible (i : Nat) (b : Bool) :
    Lane.View (start i b (load stock)) (aligned (board i b)) (port i b-2) 0 := by
  intro j _
  have q := (ready i b (load stock)).2
  have g : 2≤port i b := by unfold port;omega
  rw [aligned,show (↑(port i b-2:Nat)-↑j+179:Int)=177+↑(port i b)-↑j by omega,board]
  by_cases l : j<port i b
  · rw [if_pos (by omega),show (177+↑(port i b)-(177+↑(port i b)-↑j):Int).toNat=j by omega]
  · rw [if_neg (by omega),background,if_pos (by omega),
      show (177-(177+↑(port i b)-↑j):Int).toNat=j-port i b by omega]
    have e := congrFun q (j-port i b)
    rwa [drop,Nat.add_sub_of_le (by omega)] at e

theorem input (i : Nat) (b : Bool) :
    Shows (aligned (board i b)) 2 ((stack (4*i+b.toNat)).reverse++face) ∧
    drop (Three.western (aligned (board i b))) 2=load stock := by
  refine ⟨((visible i b).history (by decide) ?_).mp ?_,
    followingSide (fun z l => patch i b z (Or.inl l))⟩
  · rw [List.length_append,List.length_reverse,stack,train_size,show face.length=26 by rfl]
    unfold port;omega
  rw [Nat.sub_add_cancel (by unfold port;omega)]
  exact (ready i b (load stock)).1

theorem relocate (y : Row) (s z : Int) (t : Nat) :
    Rule30.run (fun j => y (j+s)) t z=Rule30.run y t (z+s) := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
      show z-1+s=z+s-1 by omega,show z+1+s=z+s+1 by omega]

theorem timer (b : Bool) (l : j≤m) :
    Rule30.run (board (7*m) b) (539+984*j) 0=(!b || decide (j<m)) := by
  obtain ⟨h,d⟩ := input (7*m) b
  have e := point (m:=m) (b:=b) (by decide) h d l
  unfold aligned at e
  rw [relocate] at e
  exact e

end Field.Crystal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
