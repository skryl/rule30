import Rule30.QueueVetoParityClock

/-! The entire moving half-line starting at the generated head
returns at the later reservation. This does not require the
source state or any more western tap to recur. -/
namespace Rule30.QueueVeto.Parity
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)

variable (w : Word) (b : Bool)

def port (t : Nat) := pin w+↑t-site w b
def image := ref.row (bias w.length+2^cursor w*(3+2*b.toNat))

theorem restore (t : Nat) (s : Shape (cursor w) (stride w b*entry w b+t) b)
    (i : Int) (l : pin w≤i) :
    frame (bare w b) t i=image w b i := by
  obtain ⟨u,h⟩ := s
  rw [retain _ _ _ _ l,preload,Nat.add_assoc,h,Nat.mul_add,←Nat.add_assoc,
    ←Nat.mul_assoc (2^cursor w) 4,show 2^cursor w*4=2^(cursor w+2) from
      (Nat.pow_add 2 (cursor w) 2).symm]
  exact ref.periodic _ _ _ _ (Int.lt_of_lt_of_le (ref.decrease _) l)

theorem carried (i : Int) (l : pin w≤i) :
    frame (bare w b) (date w b) i=frame (bare w b) (activation w b) i := by
  rw [restore _ _ _ (captureShape ..) i l,restore _ _ _ (activateShape ..) i l]

theorem locate : port w b (date w b)=atSite w.length := by
  have h := physicalSite w b
  unfold station Copper.port at h
  unfold port
  omega

theorem relative (t : Nat) (i : Int) :
    run (start w b) t (port w b t+i)=frame (bare w b) t (pin w+i) := by
  rw [start,Copper.translate,port,frame]
  congr 1
  omega

theorem repeating (i : Int) (l : 0≤i) :
    contact w b (atSite w.length+i)=
      run (start w b) (activation w b) (port w b (activation w b)+i) := by
  rw [contact,←locate w b,relative,relative,carried _ _ _ (by omega)]

theorem above (i : Int) (l : pin w<i) : image w false i=image w true i := by
  have a : 2^cursor w*(3+2*Bool.toNat true)=
      2^cursor w*(3+2*Bool.toNat false)+2^(cursor w+1) := by
    rw [Nat.pow_succ,←Nat.mul_add];rfl
  rw [image,image,a,←Nat.add_assoc,(ref.front _ _).2 _ l]

theorem same (i : Int) (l : i≠atSite w.length) : contact w false i=contact w true i := by
  let u := i-atSite w.length
  have m : pin w+u≠pin w := by unfold u;omega
  have r (a : Bool) : contact w a i=frame (bare w a) (date w a) (pin w+u) := by
    have h := relative w a (date w a) u
    rw [locate,show atSite w.length+u=i by unfold u;omega] at h
    exact h
  rw [r,r]
  rcases Int.lt_or_gt_of_ne m with h|h
  · rw [bare,bare,Copper.plug,Copper.plug,Copper.lower _ _ _ _ _ h,Copper.lower _ _ _ _ _ h]
  rw [restore _ _ _ (captureShape ..) _ (Int.le_of_lt h),
    restore _ _ _ (captureShape ..) _ (Int.le_of_lt h),above _ _ h]

theorem activeEarly : activation w b<date w b := by
  have g := Queue.Binary.bounds (rest w b)
  have h := Nat.mul_le_mul_left (2^cursor w) g.2
  have len : cursor w+(rest w b).length=finish w.length := by
    rw [lengthRest]
    have := small w
    omega
  rw [Nat.pow_succ,←Nat.mul_assoc,←Nat.pow_add,len,Nat.mul_add] at h
  have p : 2^cursor w≤2^finish w.length :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have l := priced w b
  rw [age,Nat.mul_add,Nat.mul_left_comm _ 2] at l
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (show time w b (cursor w)≤10*2^finish w.length
    by omega)) (byDate ..)

theorem early (a : bit w b=false) : physical w b (finish w.length+1)<date w b := by
  have q : time w b (finish w.length+1)≤10*2^finish w.length := by
    change age _ (current w b (finish w.length+1)).tape-entry w b≤_
    rw [show (current w b (finish w.length+1)).tape=[] from drain w b a,age,Nat.pow_succ,
      show body []=0 from rfl]
    omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ q) (byDate ..)

end Rule30.QueueVeto.Parity
