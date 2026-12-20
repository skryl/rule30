import Rule30.GridRevisitVisitQuadPulseResultEdit
import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakeLaunch

/-!
An exact handoff to an unbounded counter. The input can now contain any number of complete groups of 96 autonomous operations. Beyond a finite prefix its western tail is a fixed 152-cell periodic field. Marker choice is still a single input bit.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Power
open Ruler (frame)
open Three (western)
open Arithmetic (Agree)
open Twin.Stage

def length (i : Nat) := 96*i+2
def supply (i : Nat) := 5462+8192*(32*i)
def start (i : Nat) := 16+56*supply i
def load (i : Nat) (a : Tape) (h : Bool) :=
  Field.Machine.Fixed.supply (supply i) h (program (length i) a)
def epoch (i : Nat) := date (length i)

variable {x a s : Tape} {n w d u i j k t : Nat} {h b c f : Bool}

theorem setup (i : Nat) (a : Tape) (h : Bool) :
    Running (load i a h) (start i) (count (length i)) h ∧
    drop (load i a h) (start i)=program (length i) a := by
  rw [show count (length i)=3*supply i by unfold count length supply;omega]
  exact Field.Machine.Fixed.start _ _ _

theorem pin (i : Nat) (a : Tape) (h : Bool) (r : Nat) :
    load i a h r=if r=9 then h else load i a false r := by
  have e : ∀u : Fin 16, ∀v : Bool, (Field.head v).testBit u.val=
      if u.val=9 then v else (Field.head false).testBit u.val := by decide +kernel
  unfold load Field.Machine.Fixed.supply
  by_cases t : r<16
  · rw [Rec.concat,Rec.concat,if_pos t,if_pos t];exact e ⟨r,t⟩ h
  rw [Rec.concat,Rec.concat,if_neg t,if_neg t,if_neg (by omega)]

theorem pair (i : Nat) (b c : Bool) :
    State (frame (source b c) (98304*(length i-1))) 1 (!b,c) (false,true) ∧
    State (frame (source b c) (98304*length i)) 2 (b,c) (true,false) := by
  rw [show 98304*(length i-1)=3145728*(3*i)+98304 by unfold length;omega,
    show 98304*length i=3145728*(3*i)+98304*2 by unfold length;omega,
    Ruler.add,Ruler.add]
  exact advances ((initial b c).rounds (3*i))

theorem armed (g : Role a b c) (h : Bool) (i : Nat) :
    input (load i a h) (start i) (source b c) := by
  have z : Agree 42 a (fillTrace (sequence (length i)) (mount (source b c))) := by
    rw [sequence,fill_append,spun (initial b c).pair.clock.east,
      show 12*(8192*length i)=98304*length i by omega]
    exact fun r l => (g r l).trans ((raw (pair i b c).2 r l).symm)
  have u := Zero.Cycle.undo z (sequence (length i))
  rw [Repeat.unpacked] at u
  rw [input,(setup i a h).2]
  exact u

private theorem fired {m : Nat} {y : Row}
    (z : State (frame y (98304*(m-1))) 1 (!b,c) (false,true) ∧
      State (frame y (98304*m)) 2 (b,c) (true,false))
    (e : Running x n (count m) h) (f : Three.East y 0) (s : input x n y) :
    steps x (date (m-1)) (n+38)=(!b) ∧ steps x (date m) (n+38)=b ∧
    Contact (steps x (contactDate m)) n h b c true false := by
  have u := kept e f s (i:=m-1) (by omega)
  have v := kept e f s (i:=m) (by omega)
  exact ⟨(u 38 (by decide)).trans (congrArg Prod.fst z.1.pair.data),
    (v 38 (by decide)).trans (congrArg Prod.fst z.2.pair.data),contact e f s z.2⟩

theorem generated (g : Role a b c) (i : Nat) (h : Bool) :
    let x := load i a h
    let n := start i
    steps x (date (length i-1)) (n+38)=(!b) ∧ steps x (epoch i) (n+38)=b ∧
    Contact (steps x (contactDate (length i))) n h b c true false := by
  dsimp only [epoch]
  exact fired (pair i b c) (setup i a h).1 (initial b c).pair.clock.east (armed g h i)

theorem fresh (q : Receiver a h d w f s) (i : Nat) :
    Running (steps (load i a h) (epoch i+d)) (start i+w) 0 f ∧
    drop (steps (load i a h) (epoch i+d)) (start i+w)=s := by
  unfold epoch
  exact execute q (by unfold start;omega) (setup i a h).1 (setup i a h).2

theorem mark (q : ContactReceiver a h t k d w s) (i : Nat) (z : Bool) :
    let y := set (load i a h) (start i) (epoch i+t) k z
    Running (steps y d) (start i+w) 0 z ∧ drop (steps y d) (start i+w)=s := by
  obtain ⟨u,v⟩ := full (setup i a h).1 (setup i a h).2
  dsimp only
  rw [set,steps_add,epoch]
  exact q (by unfold start;omega) u v z

theorem more (hn : 2≤n) (p : Running x n 0 b) (e : drop x n=Wake.stock) (j : Nat) :
    Running (steps x (96*j)) (n+152*j) (if b then 0 else j) b ∧
    drop (steps x (96*j)) (n+152*j)=Wake.stock := by
  cases b
  · exact Wake.pump (b:=true) hn p e j
  exact Wake.pump (b:=false) hn p e j

theorem countUp (q : Receiver a h d w f Wake.stock) (i j : Nat) :
    let x := steps (load i a h) (epoch i+d+96*j)
    let n := start i+w+152*j
    Running x n (if f then 0 else j) f ∧ drop x n=Wake.stock := by
  obtain ⟨u,v⟩ := fresh q i
  dsimp only
  rw [steps_add]
  exact more (by unfold start;omega) u v j

theorem setCount (q : ContactReceiver a h t k d w Wake.stock) (i j : Nat) (z : Bool) :
    let y := set (load i a h) (start i) (epoch i+t) k z
    let x := steps y (d+96*j)
    let n := start i+w+152*j
    Running x n (if z then 0 else j) z ∧ drop x n=Wake.stock := by
  obtain ⟨p,e⟩ := mark q i z
  dsimp only
  rw [steps_add]
  exact more (by unfold start;omega) p e j

end Quad.Pulse.Power

end Rule30.Grid.Revisit.Visit
