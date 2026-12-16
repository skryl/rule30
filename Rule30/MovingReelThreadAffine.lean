import Rule30.MovingReelThreadLine

/-!
One live bit reaches every later early pin. Changing either the
early input or late output in a separate copy reverses every later
reading. This supplies one physical connection at Drum coordinates,
with its own medium and no independently stored second packet.
-/
namespace Rule30.MovingReel.Thread
open ForwardLoom.Braid (view view_run)

def trial (z : Row) (u t : Nat) : Row := fun i=>
  let x := run z (39*u+t)
  if i=position u-1 then !(x i) else x i

def pin (z : Row) (u : Nat) := run z (39*u) (position u-1)
def tap (z : Row) (u : Nat) := run z (39*u+8) (position u-1)
def dual (z : Row) (u : Nat) := run z (39*u+7) (position u)

variable {z : Row} {b : Bool} {u v : Nat}

theorem alignment (z : Row) (u t : Nat) :
    view (trial z u t) (position u)=toggle (run (block z u) t) := by
  funext i
  rw [block,view_run]
  simp only [toggle,view,trial,←run_add,show position u+i=position u-1 ↔ i= -1 by omega]

theorem Live.early (h : Live z b) (l : u≤v) :
    run (trial z u 0) (39*(v-u)) (position v-1)=(!b) := by
  have f := (h.recur u).invert
  rw [←show run (block z u) 0=block z u by rfl,←alignment] at f
  have g := (f.read (v-u)).1
  rwa [view_run,view,show position u+(position (v-u)-1)=position v-1 by unfold position;omega] at g

theorem Live.late (h : Live z b) (l : u<v) :
    run (trial z u 8) (39*(v-u)-8) (position v-1)=(!b) := by
  have f := ((h.recur u).along true).1
  rw [after,Thread.late,←alignment,view_run,Bool.xor_true] at f
  have g := (f.read (v-u-1)).1
  rw [view_run,view_run,view,view,←run_add,
    show 31+39*(v-u-1)=39*(v-u)-8 by omega,
    show position u+(-18+(position (v-u-1)-1))=position v-1 by unfold position;omega] at g
  exact g

theorem Live.connect (h : Live z b) (l : u<v) :
    Thread.pin z u=b ∧ dual z u=(!b) ∧ tap z u=b ∧ Thread.pin z v=tap z u ∧
    run (trial z u 0) (39*(v-u)) (position v-1)=(!b) ∧
    run (trial z u 8) (39*(v-u)-8) (position v-1)=(!b) :=
  let a := h.read u
  ⟨a.1,a.2.1,a.2.2,(h.read v).1.trans a.2.2.symm,h.early (by omega),h.late l⟩

def width (m : Nat) := 254+41*m
def source (m j k : Nat) := width m*j+k
def target (m s j i r : Nat) := width m*(s+(3+m)*j+i)+r

theorem later {m s j i k r : Nat} (p : 0<s) (q : k<width m) :
    source m j k<target m s j i r := by
  have a : j+1≤s+(3+m)*j+i := by rw [Nat.add_mul];omega
  have f := Nat.mul_le_mul_left (width m) a
  rw [Nat.mul_succ] at f
  unfold source target
  omega

theorem affine (b : Bool) (m s j i k r : Nat) (p : 0<s) (q : k<width m) :
    let z := seed b
    let u := source m j k
    let v := target m s j i r
    Thread.pin z u=b ∧ dual z u=(!b) ∧ tap z u=b ∧ Thread.pin z v=tap z u ∧
    run (trial z u 0) (39*(v-u)) (position v-1)=(!b) ∧
    run (trial z u 8) (39*(v-u)-8) (position v-1)=(!b) :=
  (initial b).connect (later p q)

end Rule30.MovingReel.Thread
