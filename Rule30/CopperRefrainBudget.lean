import Rule30.CopperRefrainContact

/-! A terminal high always has at least six cells left. The bounded timing correction preserves enough room for a complete set of recurrent reports. -/
namespace Rule30.Copper.Refrain
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Mirror (tape)
open Forte (rig)

private theorem middle (P : Word) (p : Bool) (i : Nat) (l : i≤6) :
    6≤(iterateSource CTS.next (Weave.start (Track.Latch.machine P).compile (p,[false]))
      (8+i)).tape.length := by
  have m := Weave.middleAt (Track.Latch.machine P).compile (p,[false])
  rw [show 8*(p,[false]).2.length=8 from rfl] at m
  rw [Code.plus,m]
  dsimp only
  have z := Track.Origin.count_bound
    (Weave.pivot (Track.Latch.machine P).compile p
    (Weave.stream (Track.Latch.machine P).compile (p,[false]))) i
  cases p <;> change 12≤i+_ at z <;> omega

theorem room (P : Word) (i : Nat) (l : i<40) (h : High (Track.Latch.seed P) i) :
    6≤(iterateSource CTS.next (Track.Latch.seed P) i).tape.length := by
  rw [Track.Latch.high_iff,Nat.mod_eq_of_lt l] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact (by decide : 6≤8)
  · exact middle P false 2 (by decide)
  · rw [Track.Latch.seed,Track.Latch.half]
    exact (by decide : 6≤8)
  rw [show (34:Nat)=20+14 from rfl,Code.plus,Track.Latch.seed,Track.Latch.half]
  exact middle P true 6 (by decide)

theorem limit (q : Socket) (u : Word) (i : Nat)
    (e : age 0 u≤2^i) (s : 6≤(state q.prog u i).tape.length) :
    3*date q u i≤4*q.time u i := by
  have l : 2^6≤body (state q.prog u i).tape+1 := Nat.le_trans
    (Nat.pow_le_pow_right (by decide) s) (Queue.Binary.bounds _).1
  have h : 13*2^i≤age i (state q.prog u i).tape := by
    rw [age,Nat.mul_comm 13]
    exact Nat.mul_le_mul_left _ (by omega)
  have b := bound (Chant.reader q u) i
  rw [date,Socket.time,Nat.mul_left_comm 3,Nat.mul_left_comm 4]
  apply Nat.mul_le_mul_left
  unfold instant Socket.strobe Queue.Binary.elapsed
  omega

theorem stretch {x y j i : Nat} (e : Bellows.terminal x y j) (l : i<40)
    (h : High (Scale.initial x y) (j+i)) :
    3*launch x y (j+i)≤4*Bellows.time x y (j+i) := by
  apply limit
  · have g := Bellows.later e
    exact Nat.le_trans (startAge x y) (Nat.pow_le_pow_right (by decide) (by omega))
  change 6≤(iterateSource CTS.next (Scale.initial x y) (j+i)).tape.length
  unfold Bellows.terminal at e
  rw [Code.plus,e]
  rw [High,Code.plus,e] at h
  exact room _ _ l h

end Rule30.Copper.Refrain
