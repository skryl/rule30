import Rule30.GridRevisitVisitQuadPulseStock

/-!
A generated physical site controls the entire subsequent unbounded count. The high branch keeps the new count zero. The low branch adds one at every later station. Assigning the one intermediate site in a diagnostic copy redirects all of those stations.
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

namespace Quad.Pulse.Switch
open Power (epoch)

def node (i j : Nat) := Power.start i+192+152*j
def readTime (i j : Nat) := epoch i+144+96*(j+1)+9
def site (i j : Nat) : Int := ↑(readTime i j)-↑(node i (j+1))
def pinSite (i : Nat) : Int := ↑(epoch i+46:Nat)-↑(Power.start i+39:Nat)
def override (i : Nat) (b c h z : Bool) :=
  Rec.trial (row (machine i b c h)) (epoch i+46) (pinSite i) z

theorem grow (i j : Nat) (b c h : Bool) :
    let x := steps (machine i b c h) (epoch i+144+96*j)
    let n := node i j
    Running x n (if writeC h b c then 0 else j) (writeC h b c) ∧ drop x n=Wake.stock :=
  Power.countUp (receiver h b c Wake.stock) i j

theorem forced (i j : Nat) (b c h z : Bool) :
    let y := set (machine i b c h) (Power.start i) (epoch i+46) 39 z
    let x := steps y (98+96*j)
    let n := node i j
    Running x n (if z then 0 else j) z ∧ drop x n=Wake.stock :=
  Power.setCount (contactReceiver h b c Wake.stock) i j z

private theorem one {x : Tape} {n j : Nat} {z : Bool}
    (a : Running x n (if z then 0 else j+1) z) (p : drop x n=Wake.stock) :
    steps x 9 n=z := by
  rw [Field.zeroBit a (by exact (congrFun p 0).trans rfl)]
  cases z <;> simp

theorem output (i : Nat) (b c h : Bool) :
    Rule30.run (row (machine i b c h)) (epoch i+46) (pinSite i)=writeC h b c := by
  obtain ⟨_,_,_,q,_⟩ := command i b c h Wake.stock
  dsimp only [contactDate,location] at q
  rw [show (↑(date (Power.length i)+45:Nat)-↑(Power.start i+37:Nat)-1:Int)=pinSite i by
    unfold pinSite epoch;omega] at q
  exact q

theorem reading (i j : Nat) (b c h : Bool) :
    Rule30.run (row (machine i b c h)) (readTime i j) (site i j)=writeC h b c := by
  have z : atTime (machine i b c h) (readTime i j) (node i (j+1))=writeC h b c := by
    rw [run_eq,readTime,steps_add]
    obtain ⟨u,p⟩ := grow i (j+1) b c h
    exact one u p
  simpa only [atTime,Cascade.frame,Int.zero_add,site] using z

theorem reused (i j : Nat) (b c h : Bool) :
    Rule30.run (row (machine i b c h)) (readTime i j) (site i j)=
      Rule30.run (row (machine i b c h)) (epoch i+46) (pinSite i) := by rw [reading,output]

theorem reroute (i j : Nat) (b c h z : Bool) :
    Rule30.run (override i b c h z) (98+96*(j+1)+9) (site i j)=z := by
  let x := machine i b c h
  let n := Power.start i
  let t := epoch i+46
  have e := Pulse.physical x n t 39 z (98+96*(j+1)+9) (node i (j+1))
  have q : t+(98+96*(j+1)+9)=readTime i j := by unfold readTime t;omega
  rw [q,steps_add] at e
  obtain ⟨u,p⟩ := forced i (j+1) b c h z
  exact e.trans (one u p)

end Quad.Pulse.Switch

end Rule30.Grid.Revisit.Visit
