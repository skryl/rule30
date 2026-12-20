import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoSwitchPin

/-!
One-row observation and causal tests for the selectable clamp. Repeating earlier keep slots changes neither the logical input nor the supplied tape at entry.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Switch
open Three (western)
open Ruler (frame)

def Output (x : Row) (w i : Nat) (b : Bool) (s : Tape) :=
  Shows x w (result b i) ∧ drop (western x) w=s

def prior : Nat → Tape → Tape
  | 0,s => s
  | k+1,s => Keep.load (prior k s)

def input (h k : Nat) (b : Bool) (s : Tape) := Loop.install h (prior k (load b s))

variable {x : Row} {s : Tape} {w i : Nat} {b : Bool}

private theorem size (i : Nat) (b : Bool) : (result b i).length≤48*i+26 := by
  rw [result,List.length_append,List.length_reverse,stack,Field.train_size,number,mode]
  split <;> split <;>
    simp only [show omega3.length=9 by rfl,show fence.length=26 by rfl] <;> omega

theorem read (e : 2≤w) (h : Reset.Stored x w (4*i)) (d : drop (western x) w=load b s) :
    western (frame x 216) (w+278)=(b ^^ decide (i=0)) ∧
    Output (frame x 408) (w+632) i b s ∧
    (0<i → ∀z,Output (frame (force (frame x 216) (w+278) z) 192) (w+632) i z s) := by
  let n := 1000+96*i
  have v := view x n
  have g := (v.history e (u:=(stack (4*i)).reverse++fence)
    (by rw [List.length_append,List.length_reverse,stack,Field.train_size,show fence.length=26 by rfl]
        unfold n;omega)).mpr h
  have a := (v.tail (by omega : 0≤n+w)).trans d
  have m := pin (by omega) g a
  obtain ⟨q,r⟩ := run (by omega) g a
  rw [Nat.add_assoc] at m q r
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · change drop (western (frame x 216)) (w+278) 0=_
    rw [←(v.advance 216).tail (by unfold n;omega)]
    exact m
  · exact ((v.advance 408).history (by omega) (by have := size i b;unfold n;omega)).mp q
  · exact ((v.advance 408).tail (by unfold n;omega)).symm.trans r
  intro l z
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1≤i)
  rw [Nat.add_comm 1 j] at g ⊢
  obtain ⟨p,u⟩ := select (by omega) g a z
  rw [Nat.add_assoc n w 278,Nat.add_assoc n w 632] at p u
  have t := ((v.advance 216).edit (w+278) z).advance 192
  exact ⟨(t.history (by omega) (by have := size (j+1) z;unfold n;omega)).mp p,
    (t.tail (by unfold n;omega)).symm.trans u⟩

theorem entry (e : 2≤w) (h : Reset.Stored x w (4*i)) {k : Nat}
    (d : drop (western x) w=prior k s) :
    Reset.Stored (frame x (408*k)) (w+632*k) (4*i) ∧
    drop (western (frame x (408*k))) (w+632*k)=s := by
  induction k generalizing x w with
  | zero => rw [Ruler.origin];exact ⟨h,d⟩
  | succ k ih =>
    obtain ⟨_,u,a⟩ := Keep.read e h d
    rw [show 408*(k+1)=408+408*k by omega,Ruler.add,
      show w+632*(k+1)=w+632+632*k by omega]
    exact ih (by omega) u a

theorem installed (h k : Nat) (b : Bool) (s : Tape) :
    let x := input h k b s
    let y := frame x (408*k)
    let w := 36+632*k
    western (frame y 216) (w+278)=(b ^^ decide (h=0)) ∧
    Output (frame y 408) (w+632) (2*h) b s ∧
    (0<h → ∀z,Output (frame (force (frame y 216) (w+278) z) 192) (w+632) (2*h) z s) := by
  have p := Loop.ready h (prior k (load b s))
  have a : Reset.Stored (input h k b s) 36 (4*(2*h)) := by
    rw [show 4*(2*h)=8*h by omega]
    exact p.live
  obtain ⟨u,d⟩ := entry p.space a p.payload
  have g := read (by omega) u d
  rw [show decide (2*h=0)=decide (h=0) by simp;omega,show (0<2*h)=(0<h) by simp] at g
  exact g

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Switch

end Rule30.Grid.Revisit.Visit
