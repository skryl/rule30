import Rule30.TrackChimeFrostFlightStencilFirst

/-! Start a westbound pilot at the eastern tip of a command.
At each tick sense the two sites just east of the command ray.
The pilot meets them at the very first live burst. An empty
command produces a strictly earlier burst. -/
namespace Rule30.TrackChime.Frost.Flight.Stencil
open HiddenTile.Ivy.Fifo (Word)
open Online (At)
set_option Elab.async false
set_option maxHeartbeats 500000

def receiver (i n : Nat) := offset i+↑n
def pilot (n t : Nat) := (15:Int)+↑n-↑t
def apart (i n t : Nat) := receiver i (n+t)+2<pilot n t
def Early (x : Row) (i n : Nat) := ∃t,apart i n t ∧ sense x i (n+t)=true
def crossing (i : Nat) := (singleton.distance (3*i+1)-1)/2

theorem geometry (i n t : Nat) : apart i n t ↔ t<crossing i := by
  have a : offset i=15-↑(singleton.distance (3*i+1)) := rfl
  unfold apart receiver crossing pilot
  omega

theorem touches (i n : Nat) :
    let t := crossing i
    let x := receiver i (n+t)
    pilot n t=x+1 ∨ pilot n t=x+2 := by
  have a : offset i=15-↑(singleton.distance (3*i+1)) := rfl
  have b := positive (3*i+1)
  dsimp only
  unfold receiver pilot crossing
  omega

theorem firstReference (i : Nat) :
    changeAt (trace i) (crossing i)=true ∧
      ∀t,t<crossing i → changeAt (trace i) t=false := by
  have a : offset i=15-↑(singleton.distance (3*i+1)) := rfl
  have q := positive (3*i+1)
  have e : leads spark (offset i) 0 (singleton.distance (3*i+1)-1) := by
    simp only [leads,ray,Ruler.origin,spark,decide_eq_true_eq,decide_eq_false_iff_not]
    constructor
    · omega
    intro j l;omega
  simpa only [crossing,Nat.zero_add,sampled] using hit e

variable {w u : Word} {b : Bool} {i n : Nat}

theorem liveSample (g : Online.At w i (b::u) n) (t : Nat) :
    Ruler.frame (seed w) (n+t) (offset i)=(trace i t ^^ !b) := by
  have e : Ruler.frame (seed w) (n+t) (offset i)=trace i (t+(age w+n)) := by
    rw [seed,←Ruler.add,show age w+(n+t)=t+(age w+n) by omega];rfl
  rw [e,g,Snap.beginTime,Snap.pack]
  cases b
  · rw [show (1+(Snap.letter false+8*Snap.pack u))*unitAt i=
        2*unitAt i+4*unitAt i*(1+2*Snap.pack u) by
      rw [show Snap.letter false=5 from rfl,Nat.mul_comm 4 (unitAt i),
        Nat.mul_assoc,Nat.mul_comm 2 (unitAt i),←Nat.mul_add,Nat.mul_comm _ (unitAt i)]
      congr 1;omega,
      ←Nat.add_assoc,recurrent (complement i),complement i,Bool.not_false,Bool.xor_true]
  rw [show (1+(Snap.letter true+8*Snap.pack u))*unitAt i=
        4*unitAt i*(1+2*Snap.pack u) by
      rw [show Snap.letter true=3 from rfl,Nat.mul_comm 4 (unitAt i),
        Nat.mul_assoc,Nat.mul_comm _ (unitAt i)]
      congr 1;omega,
    recurrent (complement i),Bool.not_true,Bool.xor_false]

theorem stepSense (x : Row) (i n : Nat) :
    sense x i n=(Ruler.frame x n (offset i) ^^ Ruler.frame x (n+1) (offset i)) := by
  have e : Ruler.frame x (n+1) (offset i)=(Ruler.frame x n (offset i) ^^ sense x i n) := by
    unfold Ruler.frame sense
    rw [run,Rule30.step,localRule]
    congr 2 <;> congr 1 <;> omega
  rw [e]
  cases Ruler.frame x n (offset i) <;> cases sense x i n <;> rfl

theorem liveBurst (g : Online.At w i (b::u) n) (t : Nat) :
    sense (seed w) i (n+t)=changeAt (trace i) t := by
  rw [stepSense,liveSample g,Nat.add_assoc,liveSample g,changeAt]
  cases b <;> cases trace i t <;> cases trace i (t+1) <;> rfl

end Rule30.TrackChime.Frost.Flight.Stencil
