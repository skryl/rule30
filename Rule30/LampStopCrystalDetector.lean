import Rule30.LampStopCrystalClock
import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalOrbit
import Rule30.LampStopEchoBreak

/-!
A 48-tick clock can be tested by two sites at two dates, or by
a single 98-site snapshot. A broken clock anywhere sufficiently
far west must trip this test by left permutivity.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Crystal.Watch
open Fifteen Branch Pick Short Twin Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Grid.Revisit.Visit
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows trit)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet
open Three (western)
variable {x y : Row} {n i k t m : Nat} {b : Bool} {r a : Int}

def Fires (x : Row) (j : Int) :=
  frame x 48 j≠x j ∨ frame x 48 (j+1)≠x (j+1)

def test (w : Nat) : Bool :=
  let p := Packet.evolve w 48
  p.testBit 0!=w.testBit 0 || p.testBit 1!=w.testBit 1

theorem localTest {w : Nat} (h : Packet.Has x a 98 w) :
    Fires x a ↔ test w=true := by
  have e := h.after (m:=2) 48 (by decide)
  have p := e 0 (by decide)
  have q := e 1 (by decide)
  have u := h 0 (by decide)
  have v := h 1 (by decide)
  simp only [Int.natCast_zero,Int.natCast_one,Int.add_zero] at p q u v
  rw [Fires,test,frame,frame,←p,show a+1+↑(48:Nat)=a+↑(48:Nat)+1 by omega,←q,←u,←v]
  simp

theorem offset (x : Row) (t : Nat) (j : Int) :
    frame (Rule30.run x t) 48 j=Rule30.run (frame x 48) t j := by
  have g := congrFun (Ruler.add x 48 t) (j-↑t)
  rw [frame,frame,Int.sub_add_cancel,show j-↑t+↑(48+t:Nat)=j+↑(48:Nat) by omega] at g
  rw [frame,←Rule30.run_add,Nat.add_comm t 48,g]

variable {j : Int}
private theorem extend (d : Nat)
    (h : ∀u,t≤u → u≤t+d →
      Rule30.run x u j=Rule30.run y u j ∧ Rule30.run x u (j+1)=Rule30.run y u (j+1)) :
    Rule30.run x t (j-↑d)=Rule30.run y t (j-↑d) ∧
    Rule30.run x t (j-↑d+1)=Rule30.run y t (j-↑d+1) := by
  induction d generalizing t with
  | zero => simpa using h t (by omega) (by omega)
  | succ d ih =>
    obtain ⟨p,q⟩ := ih (t:=t) (fun _ a b=>h _ a (by omega))
    have a := (ih (t:=t+1) (fun _ a b=>h _ (by omega) (by omega))).1
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,localRule,localRule,p,q] at a
    rw [show j-↑(d+1:Nat)=j-↑d-1 by omega,Int.sub_add_cancel]
    exact ⟨by simpa using congrArg (fun z => z ^^ (Rule30.run y t (j-↑d) ||
      Rule30.run y t (j-↑d+1))) a,p⟩

theorem reaches (l : r≤j) (b : frame (Rule30.run x t) 48 r≠Rule30.run x t r) :
    ∃s,t≤s ∧ s≤t+(j-r).toNat ∧ Fires (Rule30.run x s) j := by
  apply Classical.byContradiction
  intro a
  apply b
  rw [offset]
  have z : ∀u,t≤u → u≤t+(j-r).toNat →
      Rule30.run (frame x 48) u j=Rule30.run x u j ∧
      Rule30.run (frame x 48) u (j+1)=Rule30.run x u (j+1) := by
    intro u p q
    rw [←offset,←offset]
    exact ⟨Classical.byContradiction (fun g=>a ⟨u,p,q,.inl g⟩),
      Classical.byContradiction (fun g=>a ⟨u,p,q,.inr g⟩)⟩
  have d := (extend _ z).1
  rwa [show j-↑(j-r).toNat=r by omega] at d

end Field.Crystal.Watch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
