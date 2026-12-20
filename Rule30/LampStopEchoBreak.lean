import Rule30.BobbinLogicTailBoundaryPulsePostLive

/-!
A stationary 26-site test for the breakdown of a twelve-tick
clock. A break to the west forces a break on at least one of
two adjacent rays at the detector, with bounded extra latency.
-/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
open Ruler (frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option Elab.async false

def Fires (x : Row) (j : Int) :=
  frame x 12 j≠x j ∨ frame x 12 (j+1)≠x (j+1)

def test (w : Nat) : Bool :=
  let p := Packet.evolve w 12
  p.testBit 0!=w.testBit 0 || p.testBit 1!=w.testBit 1

variable {x y : Row} {j r : Int} {w t : Nat}

theorem localTest (h : Packet.Has x j 26 w) :
    Fires x j ↔ test w=true := by
  have a := h.after (m:=2) 12 (by decide)
  have p := a 0 (by decide)
  have q := a 1 (by decide)
  have u := h 0 (by decide)
  have v := h 1 (by decide)
  simp only [Int.natCast_zero,Int.natCast_one,Int.add_zero] at p q u v
  rw [Fires,test,frame,frame,←p,show j+1+↑(12:Nat)=j+↑(12:Nat)+1 by omega,←q,←u,←v]
  simp

theorem offset (x : Row) (t : Nat) (j : Int) :
    frame (Rule30.run x t) 12 j=Rule30.run (frame x 12) t j := by
  have g := congrFun (Ruler.add x 12 t) (j-↑t)
  rw [frame,frame,Int.sub_add_cancel,show j-↑t+↑(12+t:Nat)=j+↑(12:Nat) by omega] at g
  rw [frame,←Rule30.run_add,Nat.add_comm t 12,g]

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

theorem reaches (l : r≤j) (b : frame (Rule30.run x t) 12 r≠Rule30.run x t r) :
    ∃s,t≤s ∧ s≤t+(j-r).toNat ∧ Fires (Rule30.run x s) j := by
  apply Classical.byContradiction
  intro a
  apply b
  rw [offset]
  have z : ∀u,t≤u → u≤t+(j-r).toNat →
      Rule30.run (frame x 12) u j=Rule30.run x u j ∧
      Rule30.run (frame x 12) u (j+1)=Rule30.run x u (j+1) := by
    intro u p q
    rw [←offset,←offset]
    exact ⟨Classical.byContradiction (fun g=>a ⟨u,p,q,.inl g⟩),
      Classical.byContradiction (fun g=>a ⟨u,p,q,.inr g⟩)⟩
  have d := (extend _ z).1
  rwa [show j-↑(j-r).toNat=r by omega] at d

theorem forever (t : Nat) (j : Int) : ¬Fires (Rule30.run Post.forever t) j := by
  rw [Fires,offset,offset,Post.repeats]
  simp

end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Stop
