import Rule30.TrackSpoolSpindleThreadLoop

/-!
Every cycle issues actual X, Y and Z records of the fixed [1] high
branch, then enters every gate with the previous gate's answer. A
single replacement of the generated Z marker determines a complete
alternative future trace on the same background and gate stock.
-/
namespace Rule30.TrackSpool.Spindle.Thread
open Rule30.Forward (Op)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 5500

def control (w u : Nat → Op) (r : Nat) := if r=0 then w else u
def iterate (b : Bool) (w u : Nat → Op) (n : Nat) : Nat → Bool
  | 0 => b
  | i+1 => folded (iterate b w u n i) (control w u i) n
def port (j : Int) (n i : Nat) := j-↑(stride n*i:Nat)
def date (n r : Nat) := time n*r
def Shows (x : Row) (j : Int) (b : Bool) (w : Nat → Op) (n : Nat) :=
  paper x (j+549) 8=input b ∧
  Burst.Ytape x (j+549) 1=Burst.capture [true] b ∧
  Burst.Ztape x (j+549) 1=input b ∧
  frame x 41 (j+489)=b ∧
  (∀i,i≤n → frame x (due i) (cut j i)=folded b w i) ∧
  paper (frame x (time n)) (endAt j n) 8=input (folded b w n)
def Trace (x : Row) (j : Int) (b : Bool) (w u : Nat → Op) (n : Nat) :=
  ∀i,Shows (frame x (date n i)) (port j n i) (iterate b w u n i) (control w u i) n

variable {x : Row} {j : Int} {w u : Nat → Op} {b : Bool} {n : Nat}

theorem Armed.visit (h : Armed x j b w u n) (i : Nat) :
    Armed (frame x (date n i)) (port j n i) (iterate b w u n i) (control w u i) u n := by
  induction i with
  | zero =>
    rw [date,Nat.mul_zero,Ruler.origin,port,Nat.mul_zero,Int.natCast_zero,Int.sub_zero]
    exact h
  | succ i ih =>
    rw [date,Nat.mul_succ,Ruler.add,←date,iterate,show control w u (i+1)=u by simp [control],
      show port j n (i+1)=back (port j n i) n by unfold port back;rw [Nat.mul_succ];omega]
    exact ih.next

theorem Armed.display (h : Armed x j b w u n) : Shows x j b w n := by
  have g := h.localRun.openGate
  have t := h.localRun.run
  have e : Burst.result [true] b=input b := by cases b <;> rfl
  exact ⟨g.2.literal,g.read.1,g.read.2.trans e,g.marker,
    fun i l => (t.1 i l).raw,t.2.1.literal⟩

theorem Armed.forever (h : Armed x j b w u n) : Trace x j b w u n :=
  fun i => (h.visit i).display

theorem forever (b : Bool) (w u : Nat → Op) (n : Nat) : Trace (loop b w u n) 0 b w u n :=
  (launch b w u n).forever

theorem Armed.cause (h : Armed x j b w u n) (d : Bool) :
    let y := edit x j d
    frame x 41 (j+489)=b ∧ y (j+489)=d ∧
    (∀i,i≠j+489 → y i=frame x 41 i) ∧
    (∀i,i≤n → frame y (due i-41) (cut j i)=folded d w i) ∧
    Trace x j b w u n ∧
    Trace (frame y (time n-41)) (back j n) (folded d w n) u u n := by
  obtain ⟨_,_,a,c,g,_,p⟩ := h.localRun.cause d
  exact ⟨a,c,g,fun i l => (p.1 i l).raw,h.forever,(h.switched d).forever⟩

end Rule30.TrackSpool.Spindle.Thread
