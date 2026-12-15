import Rule30.ForwardBeatWrite

/-!
A write traverses the marker samples exactly once. After a
command with no writes, the same samples are still in the future.
The same test is live during every read and every output digit.
-/
namespace Rule30.ForwardBeat
open Rotor.Front.Pair.Compass
open Queue (data)
open Pulse (Word)
open CTS (Program Config halted)
open ForwardBounce (Desk coast)
open ForwardLocal (now)
open ForwardRhythm (Edge State Live Active Track Read Hit Write Emit)
open ForwardTandem (item)
open ForwardSlice (Device device)

inductive During (d : Nat) : Word → Desk → Edge → Prop
  | nowAt {v w x z t y} : Write d z v x t y → Inside d z x (now d (coast d x t)) true →
      During d (v::w) x z
  | later {v w x z t y} : Write d z v x t y → During d w (coast d x t) y →
      During d (v::w) x z

def Event (d : Nat) (D : Device) (s : State) :=
  ∃ e, Read d s.front s.carry e ∧
    (Inside d s.marker e.port.pose (now d (e.out d)) true ∨
      ∃ b, e.bit=some b ∧ During d (item D s.slot b) (e.out d) s.marker)

inductive Covered (d : Nat) : Word → Desk → Edge → Prop
  | done {x z} : Before d z (now d x) → Covered d [] x z
  | step {v w x z t y} : Write d z v x t y → Inside d z x (now d (coast d x t)) false →
      Covered d w (coast d x t) y → Covered d (v::w) x z

variable {p : Program} {d O n : Nat} {s : State} {c : Config p} {v w : Word}
  {z : Edge} {i : Int} {x : Desk} {e : Hit} {b : Bool}

theorem Covered.silent (h : Covered d v x z) : ¬During d v x z := by
  intro r
  induction h with
  | done => cases r
  | step m k _ ih =>
    cases r with
    | nowAt l u =>
      obtain ⟨rfl,rfl⟩ := m.unique l
      exact Bool.noConfusion (k.unique u)
    | later l t =>
      obtain ⟨rfl,rfl⟩ := m.unique l
      exact ih t

theorem outputs (g : Track p O n w z) (h : Active p O true n w x i)
    (a : Above p n w x) (v : Word) : Covered (data p).length v x z := by
  induction v generalizing w x z with
  | nil => exact .done (opening g h)
  | cons b v ih =>
    obtain ⟨_,_,l,_⟩ := g.write h b
    obtain ⟨r,m,k,o⟩ := write g h a l
    exact .step l r (ih m k o)

theorem cover (h : Live O n s c)
    (l : Read (data p).length s.front s.carry e) (k : e.bit=some b) :
    Before (data p).length s.marker (now (data p).length (e.out (data p).length)) ∧
      Covered (data p).length (item (device p) s.slot b) (e.out (data p).length) s.marker := by
  have f := h.front
  have g := h.edge
  have u := reading g f l
  refine ⟨u,?_⟩
  cases q : c.tape with
  | nil =>
    rw [q] at f
    obtain ⟨_,m,i,_⟩ := f.drain
    obtain rfl := l.unique m
    obtain rfl := Option.some.inj (k.symm.trans i)
    rw [h.slot,h.label,ForwardTandem.instruction]
    exact .done u
  | cons =>
    rw [q] at f g
    obtain ⟨_,m,_,_,a,r⟩ := f.pop
    obtain rfl := l.unique m
    exact outputs g.pop r (above a) _

theorem silent (h : Live O n s c) : ¬Event (data p).length (device p) s := by
  rintro ⟨_,l,k|⟨_,u,m⟩⟩
  · exact (reading h.edge h.front l).exclude k
  exact (cover h l u).2.silent m

end Rule30.ForwardBeat
