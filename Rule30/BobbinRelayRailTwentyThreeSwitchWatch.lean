import Rule30.BobbinRelayRailTwentyThreeSwitchInput
import Rule30.BobbinRelayRailTwentyThreeWatchClip

/-!
One initial switch bit selects a perpetual clock or a repeating
departure at any chosen nine-cell window. Both settings have the
same eastern and western backgrounds. The switch location is allowed
to depend on the initial array, but not on the value of the switch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Switch
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
open Ruler (frame)
open Transit.Panel (Matches)
variable {x y : Row} {p j : Int} {a : Data} {k r d t : Nat}
open Watch (seen code state decode alarm)

def monitor (i : Nat) : Sensor where
  depth := 372*i+179
  test := fun x => alarm (seen x (0-372*↑i))
  localize := by
    intro x y h
    apply congrArg alarm
    funext j
    exact h _ (by omega) (by omega)

def cap (k i : Nat) := 46*jump (23*k+186*i+91)
def row (k : Nat) (a : Data) (i : Nat) (b : Bool) := input (monitor i) k a (cap k i) b
def control (k : Nat) (a : Data) (i : Nat) := pin (monitor i) k a (cap k i)
def view (k : Nat) (a : Data) (i : Nat) (b : Bool) (t : Nat) :=
  seen (frame (row k a i b) t) (0-372*↑i)

theorem ready (k : Nat) (a : Data) (i : Nat) : Armed (monitor i) k a (cap k i) := by
  constructor
  · rintro ⟨t,h⟩
    change alarm (seen (frame (board 0 a) t) (0-372*↑i))=true at h
    rw [Watch.at_tick (load 0 a) i t,Watch.quiet] at h
    contradiction
  obtain ⟨t,_,l,e,_⟩ := Watch.first k a i
  exact ⟨t,l,e⟩

theorem start_ok (k : Nat) (a : Data) (i : Nat) (b : Bool) (t : Nat) (l : t≤23*k) :
    view k a i b t=Watch.code (Watch.state (a i) t) := by
  refine Eq.trans ?_ (Watch.at_tick (load 0 a) i t)
  funext j
  exact safe k a _ t l _ (by omega)

theorem switch (k : Nat) (a : Data) (i : Nat) (b : Bool) :
    row k a i b (control k a i)=(!b) ∧
    (∀j,j≠control k a i → row k a i true j=row k a i false j) ∧
    ((∃t,alarm (view k a i b t)=true) ↔ b=true) :=
  ⟨(ready k a i).bit b,sole _ _ _ _,(ready k a i).outcome b⟩

theorem silent (k : Nat) (a : Data) (i t : Nat) :
    view k a i false t=Watch.code (Watch.state (a i) t) := by
  by_cases e : view k a i false t=Watch.code (Watch.state (a i) t)
  · exact e
  obtain ⟨u,_,_,b,_⟩ := Watch.depart (start_ok k a i false) e
  exact False.elim ((ready k a i).pair.2 ⟨u,b⟩)

theorem signal (k : Nat) (a : Data) (i : Nat) :
    ∃t p : Nat,23*k<t ∧ 0<p ∧
      (∀u<t,view k a i true u=Watch.code (Watch.state (a i) u)) ∧
      Watch.decode (view k a i true t)=Watch.state (a i) t ∧
      ∀m,alarm (view k a i true (t+p*m))=true := by
  have h := ready k a i
  obtain ⟨T,l⟩ := h.pair.1
  have d : view k a i true T≠Watch.code (Watch.state (a i) T) := by
    change alarm (view k a i true T)=true at l
    intro z;rw [z,Watch.quiet] at l;contradiction
  obtain ⟨t,u,_,b,y,g⟩ := Watch.depart (start_ok k a i true) d
  exact ⟨t,span k (edge (monitor i) k a (cap k i)+1) (monitor i).depth,u,
    Nat.mul_pos (by decide) (Nat.two_pow_pos _),g,y,
    fun m => (timed (monitor i).localize k _ a t m).trans b⟩

theorem exterior (k : Nat) (w : List Bool) (i : Nat) (b : Bool) :
    (∀j, control k (store w) i<j → row k (store w) i b j=board 0 (fun _ => false) j) ∧
    ∀j : Int, j< -372*↑w.length → row k (store w) i b j=board 0 (fun _ => false) j :=
  surround _ _ _ _ _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Switch
