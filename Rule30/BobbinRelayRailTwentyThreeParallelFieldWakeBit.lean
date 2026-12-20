import Rule30.BobbinRelayRailTwentyThreeParallelFieldWakeAlign

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One explicit ordinary experiment with no alignment padding.
The only variable initial bit is at site −9. It passes through
arithmetic, a comparison, a second digit, and the receiver.
Its computed contact then selects unbounded growth or zero.
-/

namespace Field.Wake.Pipeline
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Machine Machine.Finite

def exampleProgram : Script :=
  [.digit false false .up, .compare true, .digit true false .up]

def start (c : Bool) := row (setup exampleProgram c true)

private theorem good (c : Bool) : valid exampleProgram ⟨c,0⟩ := by
  cases c <;> simp [exampleProgram,Machine.Finite.valid,Op.permit,Legal]

private theorem bit (c : Bool) : fire exampleProgram c true=c := by
  cases c <;> rfl

theorem one (c : Bool) (u : Int) :
    start c u=if u= -9 then c else start false u := by
  have a (i : Fin 16) (v : Bool) :
      (if i.val=9 then v else (Field.head false).testBit i.val)=(Field.head v).testBit i.val := by
    decide +revert +kernel
  have e : RingScan.replace (setup exampleProgram false true) 9 c=setup exampleProgram c true := by
    funext i
    rw [RingScan.replace,setup,setup,Rec.concat,Rec.concat]
    by_cases l : i<16
    · rw [if_pos l,if_pos l]
      exact a ⟨i,l⟩ c
    simp only [if_neg l,if_neg (by omega : i≠9)]
  unfold start
  rw [←e]
  simp only [RingScan.row,RingScan.replace]
  (repeat' split) <;> first | rfl | omega

theorem first (c : Bool) : Rule30.run (start c) 1677 (-811)=c :=
  (pin exampleProgram c true (good c)).trans (bit c)

theorem pulse (c : Bool) (j : Nat) :
    Rule30.run (start c) (2421+96*j) (-1181-56*↑j)=(!c) := by
  have e := signal exampleProgram c true (good c) j
  have t : time exampleProgram=1668 := by decide
  have n : port exampleProgram=2488 := by decide
  rw [bit,point,clock,station,t,n] at e
  rw [show 2421+96*j=1668+9+(639+96*(j+1))+9 by omega,
    show (-1181:Int)-56*↑j=↑(1668+9+(639+96*(j+1))+9:Nat)-↑(2488+962+152*(j+1):Nat) by omega]
  exact e

theorem invert (c : Bool) (j : Nat) :
    Rule30.run (Rec.trial (start c) 1677 (-811) (!c))
      (744+96*j) (-1181-56*↑j)=c := by
  have e := changed exampleProgram c true (good c) (!c) j
  have t : time exampleProgram=1668 := by decide
  have n : port exampleProgram=2488 := by decide
  rw [trial,site,point,clock,station,t,n,Bool.not_not] at e
  rw [show 744+96*j=639+96*(j+1)+9 by omega,
    show (-1181:Int)-56*↑j=↑(1668+9+(639+96*(j+1))+9:Nat)-↑(2488+962+152*(j+1):Nat) by omega]
  exact e

end Field.Wake.Pipeline

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
