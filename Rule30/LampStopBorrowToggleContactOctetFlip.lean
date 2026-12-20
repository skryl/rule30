import Rule30.LampStopBorrowToggleContactOctetEdit

/-!
Flip one of the five generated raw cells at an arbitrary nonfinal
visit. Slot 0 is the release key and slot 2 is the independent mode.
Slots 1, 3 and 4 carry the low, middle and high register bits.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet
open Ruler (frame)
open Packet (Has)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8100

abbrev Slot := Fin 5
def cell (j : Int) (u : Slot) := j-193-↑u.val
def toggle (x : Row) (j : Int) (u : Slot) := put x (cell j u) (!x (cell j u))

def keyAfter (b : Bool) (u : Slot) := b ^^ decide (u.val=0)
def modeAfter (d : Bool) (u : Slot) := d ^^ decide (u.val=2)
def dataAfter (q : Data) (u : Slot) : Data :=
  let m := if u.val=1 then 1 else if u.val=3 then 2 else if u.val=4 then 4 else 0
  ⟨(q.val ^^^ m)%8,by omega⟩

private theorem bits : ∀b d : Bool,∀q : Data,∀u i : Slot,
    (output (keyAfter b u) (modeAfter d u) (dataAfter q u)).testBit i.val =
      (if i.val+u.val=4 then !(output b d q).testBit i.val else
        (output b d q).testBit i.val) := by decide +kernel

variable {x : Row} {j : Int} {b d v : Bool} {q : Data} {n k i : Nat}

theorem flipped (p : Has x (j-197) 5 (output b d q)) (u : Slot) :
    Has (toggle x j u) (j-197) 5
      (output (keyAfter b u) (modeAfter d u) (dataAfter q u)) := by
  intro r e
  have g := bits b d q u ⟨r,e⟩
  dsimp only at g
  rw [g,p r e,toggle,put,cell]
  split
  · rename_i c
    have t : j-197+↑r=j-193-↑u.val := by omega
    rw [t,if_pos rfl]
  rw [if_neg (by omega)]

theorem Timing.flip (h : Timing x j n v) (p : Has x (j-197) 53 (code b d q))
    (l : i<n) (u : Slot) (e : i+k≤n) :
    Has (frame (toggle (frame x (42+12288*i)) j u) (12288*k)) (j-197) 5
      (output (Stride.output (keyAfter b u) (decide (i+k=n)) v) (modeAfter d u)
        (runReg (keyAfter b u) (modeAfter d u) (dataAfter (runReg b d q i) u) k)) := by
  have z := h.shows p (Nat.le_of_lt l)
  simp only [decide_eq_false (Nat.ne_of_lt l),Stride.output,Bool.false_and,Bool.xor_false] at z
  have a := flipped z u
  rw [show decide (i+k=n)=decide (k=n-i) by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq];omega]
  refine (h.later (Nat.le_of_lt l)).resume
    (h.write p (Nat.le_of_lt l)) (by omega) ?_ a (by omega)
  intro r w
  rw [toggle,put,cell,if_neg (by omega),←Ruler.add,Nat.add_comm _ 42]

def observation (k : Nat) := 144+12288*k
def intervene (x : Row) (j : Int) (i : Nat) (u : Slot) :=
  toggle (Rule30.run x (observation i)) (j+↑(observation i)) u

private theorem transfer (x : Row) (j : Int) (i : Nat) (u : Slot) :
    toggle (frame x (observation i)) j u=view (intervene x j i u) (observation i) := by
  funext r
  rw [toggle,put,view,intervene,toggle,put,cell,cell]
  split
  · rw [if_pos (by omega),frame,
      show j-193-↑u.val+↑(observation i)=j+↑(observation i)-193-↑u.val by omega]
  rw [if_neg (by omega),frame,Int.add_comm r]

theorem altered (h : At x j (128*n) v) (p : Has (frame x 102) (j-197) 53 (code b d q))
    (l : i<n) (u : Slot) (e : i+k≤n) :
    Has (Rule30.run (intervene x j i u) (12288*k)) (j-197+↑(observation (i+k))) 5
      (output (Stride.output (keyAfter b u) (decide (i+k=n)) v) (modeAfter d u)
        (runReg (keyAfter b u) (modeAfter d u) (dataAfter (runReg b d q i) u) k)) := by
  have a := (start h).flip p l u e
  rw [←Ruler.add,show 102+(42+12288*i)=observation i by unfold observation;omega,
    transfer,focus] at a
  intro r w
  have z := a r w
  rw [view,frame,show ↑(observation i)+(j-197+↑r)+↑(12288*k)=
    j-197+↑(observation (i+k))+↑r by unfold observation;omega] at z
  exact z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet
