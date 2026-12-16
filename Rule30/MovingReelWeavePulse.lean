import Rule30.MovingReelWeaveRegister

/-!
A physical moving bit before each fixed-clock read. All three
alternatives initially show the same successive values 010101.
The next three values distinguish the three possible Bobbin outputs.
-/
namespace Rule30.MovingReel.Weave
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Growth (replace)
open Cancel.Feedback

def track (n : Nat) (c : Cell) (t : Nat) := edge 0 (slot n c)+↑t
def leadAt (n d : Nat) := early n-d
def signal (z : Row) (n : Nat) (c : Cell) (d : Nat) :=
  run z (leadAt n d) (track n c (leadAt n d))
def reference (c : Cell) (d : Nat) :=
  charge (index 0 (slot 0 c) 0) ^^ charge (index 0 (slot 0 c) (leadAt 0 d))

variable {z : Row} {s n d : Nat} {v u : Data} {c : Cell}

theorem Live.stream (a : Live z n (c::v) s) {t : Nat}
    (l : s≤t) (h : t≤contact n c) :
    run z t (track n c t)=
      (charge (index 0 (slot n c) 0) ^^ charge (index 0 (slot n c) t)) := by
  unfold contact at h
  let j := track n c t
  have f : j<6 := by unfold j track edge ray;omega
  have g := (a.gate.ready.mount a.before).above (k:=t-s) (j:=j)
    (by unfold j track edge ray Cascade.gap finish;omega)
  rw [←run_add,Nat.add_sub_of_le l] at g
  have b := a.gate.ready.ideal.low (k:=t-s) (by omega) j f
  rw [Nat.add_sub_of_le l] at b
  rw [g,b,boundary _ _ (by unfold j track;omega)]
  exact inner _ _ _

theorem Live.pulse (a : Live z n (c::v) s) (l : d≤45) :
    signal z n c d=reference c d := by
  have r := a.room.2
  have g := (range n c).1
  unfold visit at r
  rw [signal,a.stream (by unfold leadAt early visit;omega)
    (by unfold leadAt early contact visit;omega),reference]
  congr 1
  · apply Cancel.Feedback.same
    unfold index ray slot firstSlot visit
    omega
  apply Cancel.Feedback.same
  unfold index ray slot leadAt early firstSlot visit Cancel.base
  omega

def reads (z : Row) (n : Nat) (c : Cell) :=
  [11,10,9,8,7,6,5,4,3].map (signal z n c)

theorem Live.bits (a : Live z n (c::v) s) :
    reads z n c=[false,true,false,true,false,true,decide (value c≠3),decide (value c=3),decide (value c=1)] := by
  simp only [reads,List.map_cons,List.map_nil,a.pulse (d:=11) (by decide),
    a.pulse (d:=10) (by decide),a.pulse (d:=9) (by decide),a.pulse (d:=8) (by decide),
    a.pulse (d:=7) (by decide),a.pulse (d:=6) (by decide),a.pulse (d:=5) (by decide),
    a.pulse (d:=4) (by decide),
    a.pulse (d:=3) (by decide)]
  rcases c with ⟨l,r⟩
  cases l <;> cases r <;> decide +kernel

theorem Live.influence (a : Live z n (c::v) s) (h : d≤45) :
    let t := leadAt n d
    let i := track n c t
    let w := run z t
    let after := run (replace w i (!(w i))) (contact n c-t)
    after 4≠decide (value c=3) ∧ ∀j>4,after j=run z (contact n c) j := by
  let t := leadAt n d
  let i := track n c t
  let w := run z t
  have g := (range n c).1
  have l : t≤contact n c := by unfold t leadAt early contact visit;omega
  have q : Rightmost (replace w i (!(w i))) w i :=
    ⟨by simp [replace],fun j e=>if_neg (by omega)⟩
  have e := q.after (contact n c-t)
  have p : i+↑(contact n c-t:Nat)=4 := by unfold i track edge ray;unfold contact at *;omega
  unfold w at e
  rw [p,←run_add,Nat.add_sub_of_le l] at e
  exact ⟨fun f=>e.1 (f.trans a.pins.1.symm),e.2⟩

end Rule30.MovingReel.Weave
