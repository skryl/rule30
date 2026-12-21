import Rule30.GridRevisitMajorityTrailRotorPins
import Rule30.HiddenTileFirCore

/-!
One ordinary Rule 30 orbit. The left exterior is the same period-500 pattern for all programs and inputs. A three-bit word uses three raw sites, and each instruction uses exactly one more.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}

open Field.Pair.Prime
open Field.Pair.Trio (Panel)
variable {r : Word} {z : Bool}


namespace Rotor
variable {p : Field.Pair.Bits} {q : Triple}
set_option maxHeartbeats 40000000
set_option maxRecDepth 14000

open Ripple (history)
open Field.Pair.Trio


def showRow (v : List Command) : Row :=
  HiddenTile.Fir.view (RingScan.row (seed v)) (-↑(cut v))

theorem ray (v : List Command) (t j : Nat) :
    Rule30.run (showRow v) t (↑(cut v)+↑t-↑j)=steps (raw v) (8+t) j := by
  have y := congrFun (run_eq (seed v) t) j
  rw [atTime,Cascade.frame,seed,←steps_add] at y
  rw [showRow,HiddenTile.Fir.view_run,HiddenTile.Fir.view,←y]
  congr 1
  omega

theorem exterior (v : List Command) (i : Nat) (h : 16≤i) :
    showRow v (-↑i)=steps stock 8 i := by
  have g := ray v 0 (cut v+i)
  rw [show (↑(cut v):Int)+↑(0:Nat)-↑(cut v+i:Nat)= -↑i by omega] at g
  have e : Window (raw v) (cut v) (i+1) stock := by
    intro k _
    have f := congrFun (remainder v []) k
    rw [List.append_nil] at f
    exact f
  exact g.trans (Boundary.cone e _ _ h (by omega))

theorem periodic (v : List Command) (i : Nat) (h : 16≤i) :
    showRow v (-↑(i+500:Nat))=showRow v (-↑i) := by
  rw [exterior _ _ (by omega),exterior _ _ h,Nat.add_comm i]
  exact Boundary.cone (l:=i+1) (by intro j _;rw [Nat.add_comm,period]) _ _ h (by omega)

theorem east (v : List Command) (j : Int) (h : ↑(cut v)<j) : showRow v j=false := by
  rw [showRow,HiddenTile.Fir.view,RingScan.row,if_pos (by omega)]

theorem changeOne (u v : List Command) (a z alt : Bool) (i : Int) :
    showRow (u++command a z::v) i =
      if i=↑(17+span (layout v) : Nat) then z else showRow (u++command a alt::v) i := by
  rw [showRow,showRow,HiddenTile.Fir.view,HiddenTile.Fir.view,RingScan.row,RingScan.row,
    length_pin,length_pin,literal _ _ _ _ alt]
  rw [RingScan.replace]
  split
  · rw [if_neg (by omega)]
  · split <;> split <;> first | rfl | omega

def bootList (q : Triple) : List Command := [.plain q.1,.plain q.2.1,.plain q.2.2]
def board (q : Triple) (v : List Command) := showRow (bootList q ++ v)
def duration (v : List Command) := 388+12*chargeOf v

theorem cut_boot (q : Triple) (v : List Command) :
    cut (bootList q++v)=666+span (layout v) := by
  rw [cut,layout_append,span_append,bootList]
  simp only [layout,Command.code,span_append,width,span]
  omega

theorem start (q : Triple) (v : List Command) :
    let x:=raw (bootList q++v)
    Present (steps x 396) 666 3 q ∧ drop (steps x 396) 666=build v stock := by
  have e := Logic.initRun (tape (layout (bootList q++v)) stock)
  have d : drop (raw (bootList q++v)) 72=
      intake q.1 q.2.1 (pushBit q.2.2 (build v stock)) := by
    rw [raw,e.2,build_eq,intake,pushBit,pushBit,pushBit,paid _ (supply _) _,
      ←tape_append,paid _ (supply _) _,←tape_append,paid _ (supply _) _]
    rw [bootList]
    simp only [layout,Command.code,tape_append,List.cons_append,List.nil_append]
  obtain ⟨u,w⟩ := beginRun (by decide : 2≤72) e.1 d
  have f := shift (by decide : 2≤72+396) u w
  rw [←steps_add] at f
  exact f

def observe (q : Triple) (v : List Command) (t : Nat) : Tape := fun j =>
  Rule30.run (board q v) t (↑(cut (bootList q++v))+↑t-↑j)

theorem observed (q : Triple) (v : List Command) (t : Nat) :
    observe q v t=steps (raw (bootList q++v)) (8+t) := by
  funext i
  exact ray _ t i

theorem reached (q : Triple) (v : List Command) :
    let y:=observe q v (duration v)
    let m:=cut (bootList q++v)
    Present y m (3+pulses q v) (stateAfter q v) ∧ drop y m=stock := by
  obtain ⟨h,d⟩ := start q v
  have t := execute (by decide : 2≤666) h d
  dsimp only at t ⊢
  rw [observed,duration,←Nat.add_assoc,cut_boot]
  rw [←steps_add] at t
  exact t

theorem allTime (q : Triple) (v : List Command) (k : Nat) :
    let y:=observe q v (duration v+336*k)
    let m:=cut (bootList q++v)+500*k
    let z:=stateAfter q v
    Present y m (3+pulses q v+k*(guard z).toNat) (stateAfter z (holds k)) ∧
      guard (stateAfter z (holds k))=guard z ∧ drop y m=stock := by
  obtain ⟨h,d⟩ := reached q v
  have e := endless (by rw [cut_boot];omega) h d k
  dsimp only at e ⊢
  rw [observed,←Nat.add_assoc,steps_add]
  rw [observed] at e
  exact e

end Rotor
end Trail

end Rule30.Grid.Revisit.Majority
