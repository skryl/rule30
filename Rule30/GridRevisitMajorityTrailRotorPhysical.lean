import Rule30.GridRevisitMajorityTrailRotorGateLatch
import Rule30.BobbinRelayRecPhysical

/-!
Forcing the one physical comparison at any chosen contact sets every later report and its velocity. The natural orbit and the diagnostic use the same ordinary coordinates.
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

namespace Gate
variable {h b : Bool}


open HiddenTile.Fir (view view_run)

def contact (q : Triple) (v : List Command) (k : Nat) :=
  duration v+336*k+(12*(3+pulses q v+k*(guard (stateAfter q v)).toNat)+30)

def site (q : Triple) (v : List Command) (k : Nat) : Int :=
  ↑(contact q v k)-↑(500*k+15:Nat)

theorem natural (q : Triple) (v : List Command) (k : Nat) :
    Rule30.run (board q v) (contact q v k) (site q v k)=guard (stateAfter q v) :=
  reporter q v k

theorem same (h : Bool) (k : Nat) :
    stateAfter (h,true,false) (holds k)=(h,true,false) := by
  induction k with
  | zero => rfl
  | succ k t =>
    rw [holds,stateAfter,Command.change,
      show revise (h,true,false) false=(h,true,false) by cases h <;> rfl,t]

theorem view_edit (v : List Command) (n t : Nat) (b : Bool) :
    Rec.trial (showRow v) t (↑(cut v)+↑t-↑n) b =
      view (RingScan.row (RingScan.replace (steps (raw v) (8+t)) n b)) (-↑(cut v)-↑t) := by
  have u : RingScan.replace (steps (raw v) (8+t)) n b=Rec.edited (seed v) n t b := by
    rw [Rec.edited,run_eq,seed,←steps_add]
  funext j
  rw [u,HiddenTile.Fir.view,Rec.coordinate,show -↑(cut v)-↑t+j+↑t=(-↑(cut v):Int)+j by omega,
      Rec.trial,Rec.trial,showRow,view_run,HiddenTile.Fir.view]
  have a : (j=↑(cut v)+↑t-↑n) = (-↑(cut v)+j=↑t-↑n) := by apply propext;omega
  simp only [a]

theorem causal {v : List Command} (g : stateAfter q v=(h,true,false))
    (k : Nat) (b : Bool) (j : Nat) :
    let t:=contact q v k
    let p:=site q v k
    Rule30.run (Rec.trial (board q v) t p b) (stride b*j)
       (p+↑(stride b*j)-↑(500*j:Nat))=b := by
  let m:=cut (bootList q++v)+500*k
  obtain ⟨a,_,d⟩ := allTime q v k
  rw [g,same] at a
  have qd := a.pulses.stock d stable
  have f := force (by rw [cut_boot];omega) a.mark qd b j
  rw [trial,observed,←steps_add,←steps_add,
    Nat.add_assoc 8,←g] at f
  have l : site q v k=↑(cut (bootList q++v))+↑(contact q v k)-↑(m+15) := by
    unfold site m
    omega
  dsimp only [board]
  rw [l,view_edit,view_run,HiddenTile.Fir.view]
  rw [←run_eq,atTime,Cascade.frame] at f
  exact Eq.trans (congrArg (Rule30.run _ _) (by unfold m;omega)) f

end Gate
end Rotor
end Trail

end Rule30.Grid.Revisit.Majority
