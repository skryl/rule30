import Rule30.GridRevisitVisitQuadPulseBranch

/-!
A test of residual pulse length at a live register. Every case uses the same low terminal marker. An on-time arrival writes C. At least one more ordinary pulse writes B xor C. Whenever three more pulses are available the active countdown is still present five ticks after both writes.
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

namespace Quad.Pulse.Probe
open Three (western)
open Ruler (frame)
open Twin.Stage

def live := history.reverse.drop 8 ++ history.reverse ++ history.reverse

variable {x : Tape} {y : Row} {n m r u : Nat} {b c d e : Bool}

private theorem table : ∀ b c d e : Bool,
    let q := computed live 45 (repr b c d e)
    let z := computed live 46 (repr b c d e)
    q.testBit 37=false ∧ q.testBit 38=(!b) ∧ q.testBit 39=(!c) ∧
    z.testBit 40=(b ^^ d) ∧ z.testBit 41=(e ^^ (if b then d else c)) := by
  decide +kernel

theorem waiting (z : panel x n y) (s : State y 2 (b,c) (d,e)) (f : Future x n live) :
    Contact (steps x 45) n true b c d e := by
  have g : Low (drop x n) (repr b c d e) := fun j l => (z j l).trans (raw s j l)
  obtain ⟨r,u,v,w,j⟩ := table b c d e
  exact ⟨(known f g (by decide : live.length≤45) 37 (by decide) (by decide)).trans r,
    (known f g (by decide : live.length≤45) 38 (by decide) (by decide)).trans u,
    (known f g (by decide : live.length≤45) 39 (by decide) (by decide)).trans v,
    (known f g (by decide : live.length≤46) 40 (by decide) (by decide)).trans w,
    (known f g (by decide : live.length≤46) 41 (by decide) (by decide)).trans j⟩

theorem extra (a : Running x n (count m+(r+1)) false) :
    Future (steps x (date m)) n live := by
  rw [show count m+(r+1)=8192*m+(3+r) by unfold count;omega] at a
  have f : Future (steps x (12*(8192*m))) n ((Dispatch.idle 8).reverse++live) :=
    a.delay.pulses.split.1.future
  rw [show date m=12*(8192*m)+8 by unfold date;omega,steps_add]
  exact (Live.split f).2

theorem check (a : Running x n (count (m+u)) false)
    (p : Three.East y 0) (s : input x n y)
    (g : State (frame y (98304*m)) 2 (b,c) (d,e)) :
    Contact (steps x (contactDate m)) n (decide (0<u)) b c d e := by
  by_cases q : u=0
  · rw [q,Nat.add_zero] at a
    rw [q];exact contact a p s g
  have z := kept a p s (i:=m) (by omega)
  rw [show count (m+u)=count m+(8192*u-1+1) by unfold count;omega] at a
  rw [contactDate,steps_add,decide_eq_true (by omega : 0<u)]
  exact waiting z g (extra a)

theorem remaining (a : Running x n (count (m+u)) false) (q : 0<u) :
    Running (steps x (date m+52)) n (8192*u-3) false := by
  rw [show count (m+u)=(count m+3)+(8192*u-3) by unfold count;omega] at a
  rw [show date m+52=12*(count m+3) by unfold date count;omega]
  exact a.delay

theorem visit (a : Running x n (count (2+32*u)) false)
    (s : input x n (source b c)) (j : Nat) (l : j≤u) :
    let m := 2+32*j
    Contact (steps x (contactDate m)) n (decide (j<u)) b c true false ∧
    (j<u → Running (steps x (date m+52)) n (8192*(32*(u-j))-3) false) := by
  have w : State (frame (source b c) (98304*(2+32*j))) 2 (b,c) (true,false) := by
    rw [show 98304*(2+32*j)=3145728*j+98304*2 by omega,Ruler.add]
    exact (advances ((initial b c).rounds j)).2
  rw [show 2+32*u=2+32*j+32*(u-j) by omega] at a
  have f := check a (initial b c).pair.clock.east s w
  rw [show decide (0<32*(u-j))=decide (j<u) by simp;omega] at f
  exact ⟨f,fun _ => remaining a (by omega)⟩

end Quad.Pulse.Probe

end Rule30.Grid.Revisit.Visit
