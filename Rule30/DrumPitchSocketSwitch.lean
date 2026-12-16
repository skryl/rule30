import Rule30.DrumPitchSocketGate

/-! Flipping the last lamp of a live group replaces the addressed data bit. The other bit and every remaining command survive. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open DrumMirror.Rail (Tape)

def outAt (u : Data) := index 0 u 4
def inside (u : Data) := (spec (outAt u)).output
def scratch (u : Data) := EdgeTrain.edit (late (outAt u)) 19 (!front u)
def post (u : Data) := evolve (scratch u) 1
def len (u : Data) := (spec (outAt u)).m-2
def lastPath (u : Data) : DrumMirror.Rail.Bounds :=
  [[(23,"33331")],[(23,"33331")],[(24,"13333")],[(25,"31333")]][u.val]!
def tick (y : Row) := shift (run (toggle (run y 8) (-1)) 1) 19

theorem lights : ∀u,beamVal (outAt u)=front u ∧ 2≤(spec (outAt u)).m ∧
    check 20 (inside (invert u)) [153202] (lastPath u) (len u) (post u)=true :=
  by decide +kernel

theorem remaining (y : Row) : frame (tick y) 1=fire y := by
  funext i
  rw [frame,tick,shifted,← run_add,fire,shift]
  congr 1
  omega

variable {x y : Row} {ys : List Nat} {u : Data}

theorem protectedTape (h : Tape (jump y) ys) : Tape (tick y) ys := by
  intro i lo hi
  refine Eq.trans ?_ (h i lo hi)
  rw [tick,shift,jump,shift,show 9=8+1 by rfl,run_add]
  apply light_cone
  intro j _ high
  rw [toggle,if_neg (by omega)]

theorem switch (h : Held x (seq (outAt u)++ys) 20 (spec (outAt u)).input) :
    Held (fire (film x)) ys 20 (inside (invert u)) := by
  have e : toggle (run (film x) 8) (-1)=EdgeTrain.put (run (film x) 8) (-1) (!front u) := by
    funext j
    rw [toggle,EdgeTrain.put]
    split
    · subst j
      exact congrArg Bool.not ((contacts h).2.trans (lights u).1)
    rfl
  have t : Has (toggle (run (film x) 8) (-1)) (-20) (spec (outAt u)).m (scratch u) := by
    rw [e]
    exact DrumMirror.replace (long h) 19 (!front u)
  have a := t.after (m:=len u) 1 (by have l := (lights u).2.1;unfold len;omega)
  have b : Held (tick (film x)) ([153202]++ys) (len u) (post u) := by
    refine ⟨protectedTape (halfBlock h).2,?_⟩
    intro i hi
    rw [post,a _ hi,tick,shift]
    congr 1
    omega
  have d := b.pass (by rw [List.all_cons,Carry.single];rfl) (lights u).2.2
  rw [show [153202].length=1 by rfl,remaining] at d
  exact d

end Rule30.DrumPitch.Carry.Duplex.Socket
