import Rule30.GridRevisitMajorityPromoteLoad

/-!
The generated register lends two digits to an adder on the same orbit. Its quotient determines the first positive sample on the moving output ray.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

namespace Promote
open Ripple (history)
variable {q : Bool} {z : Nat}

open Script (center blank)
variable {p : List Op} {u : Input}

def date (m r : Nat) := 168*(m+1)+24*r
def pos (r i : Nat) : Int := 24*↑r-41-↑i
def test (x : Row) (m r i : Nat) := Rule30.run x (date m r) (pos r i)

theorem observed (l : Safe p u 0) (a : Bool) (r i : Nat) (v : i<15) :
    test (row p u a) p.length r i=
      steps (source p u a) (24*(6+7*p.length+r)+32) (socket p.length+i) := by
  rw [test,show pos r i=(↑(center p.length):Int)+↑(date p.length r)-↑(socket p.length+i:Nat)
        by unfold pos date socket center;omega,
      ray l a _ v,show 8+date p.length r=24*(6+7*p.length+r)+32 by unfold date;omega]

theorem result (l : Safe p u 0) (a : Bool) :
    let k := value p u 0
    let y := test (row p u a) p.length (k/4)
    y 0=high k ∧ y 3=true ∧ y 4=bit k ∧ y 6=(bit k ^^ a) ∧
      y 10=sum (high k) (bit k) a ∧ y 14=overflow (high k) (bit k) a := by
  dsimp only
  rw [observed l a _ 0 (by decide),observed l a _ 3 (by decide),observed l a _ 4 (by decide),
      observed l a _ 6 (by decide),observed l a _ 10 (by decide),observed l a _ 14 (by decide)]
  exact (arrive l a).ready

theorem first (l : Safe p u 0) (a : Bool) (r : Nat) (h : r<value p u 0/4) :
    test (row p u a) p.length r 3=false := by
  rw [observed l a _ 3 (by decide)]
  exact (arrive l a).early (j:=6+7*p.length+r) (by unfold level;omega)

theorem add (l : Safe p u 0) (a : Bool) :
    let k := value p u 0
    let y := test (row p u a) p.length (k/4)
    4*(k/4)+4*(y 14).toNat+2*(y 10).toNat+(y 6).toNat=k+a.toNat := by
  dsimp only
  obtain ⟨_,_,_,t,s,c⟩ := result l a
  rw [t,s,c]
  generalize value p u 0=k
  have A:=recover k
  have B:=recover (k/2)
  unfold number at A B
  unfold high sum overflow
  generalize bit k=b,bit (k/2)=q at *
  cases a <;> cases b <;> cases q <;> simp at * <;> omega

end Promote
end Signed

end Rule30.Grid.Revisit.Majority
