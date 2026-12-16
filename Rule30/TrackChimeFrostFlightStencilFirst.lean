import Rule30.TrackChimeFrostFlightStencilGap

/-! The phase used in the stencil is exactly the first
eastern high at or after reference age F. A single earlier burst
on the very same binary run supplies this phase for every generated
command. -/
namespace Rule30.TrackChime.Frost.Flight.Stencil
open HiddenTile.Ivy.Fifo (Word)
open Online (At)
set_option Elab.async false
set_option maxHeartbeats 500000

theorem initialHigh (i : Nat) :
    changeAt (trace i) (gap i/2+unitAt i)=true ∧
      ∀t,t<gap i/2 → changeAt (trace i) (t+unitAt i)=false := by
  have h := hit (nearest i).1
  refine ⟨?_,fun t l => ?_⟩
  · rw [Nat.add_comm,←sampled];exact h.1
  rw [Nat.add_comm,←sampled];exact h.2 t l

theorem earliest (i : Nat) :
    phase (trace i) (unitAt i)=gap i/2 := by
  have h := initialHigh i
  have z := (picked (complement i)).2
  have f := Odometer.first_spec (chosen (trace i) (unitAt i)) (4*unitAt i)
  by_cases e : phase (trace i) (unitAt i)<gap i/2
  · rw [chosen,h.2 _ e,Bool.and_false] at z;contradiction
  by_cases l : gap i/2<phase (trace i) (unitAt i)
  · have y := f.2.1 _ l
    rw [Odometer.blank,chosen,quiet _ _ (by omega),quiet _ _ (by omega),h.1] at y
    contradiction
  omega

def sense (x : Row) (i t : Nat) :=
  run x t (offset i+↑t+1) || run x t (offset i+↑t+2)

theorem signal (w : Word) (i t : Nat) :
    sense (seed w) i t=changeAt (trace i) (age w+t) := by
  rw [←sampled,burst,sense,seed,shift,shift,ray,ray,Ruler.frame,Ruler.frame]
  congr 2 <;> omega

theorem monitor (w : Word) (i : Nat) (l : age w≤unitAt i) :
    let n := unitAt i-age w
    let u := phase (trace i) (unitAt i)
    sense (seed w) i (n+u)=true ∧ ∀t,t<u → sense (seed w) i (n+t)=false := by
  have z (t : Nat) : sense (seed w) i (unitAt i-age w+t)=
      changeAt (trace i) (t+unitAt i) := by
    rw [signal,show age w+(unitAt i-age w+t)=t+unitAt i by omega]
  dsimp only
  rw [earliest,z]
  exact ⟨(initialHigh i).1,fun t h => by rw [z];exact (initialHigh i).2 t h⟩

theorem loaded (w : Word) (i : Nat) (l : w.length≤i) : age w≤unitAt i := by
  have h : unitAt i=8^i := by rw [unitAt,Nat.pow_mul]
  rw [h,age]
  have := Nat.pow_le_pow_right (show 0<8 by omega) l
  have := Snap.within w
  omega

theorem earlier {w u : Word} {i n : Nat} (g : Online.At w i u n) (l : age w≤unitAt i) :
    unitAt i-age w+phase (trace i) (unitAt i)+4*unitAt i≤date i n := by
  have y := Nat.le_mul_of_pos_left (unitAt i) (show 0<1+Snap.pack u by omega)
  rw [←show age w+n=(1+Snap.pack u)*unitAt i from g] at y
  unfold date delay;omega

end Rule30.TrackChime.Frost.Flight.Stencil
