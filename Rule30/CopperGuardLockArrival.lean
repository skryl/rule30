import Rule30.CopperGuardLockWrite

/-!
The parity used in the initial alignment is that of a calibrated
clock ray. Neither the final contact time nor the initial sign is
needed. The warm-up marker is still present one tick after the
unperturbed first alarm.
-/
namespace Rule30.Copper.GuardLock
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)
open GuardPier (Alarm FirstAlarm alert strip span pin place rank endAt post)

variable {p : Program} {w : Word} {i : Int} {d j : Nat}

theorem parity (p : Program) (a : Nat) : distance p a%2=0 := by
  rw [distance,scale,Nat.mul_mod,Nat.mul_mod (period p),show 2^30%2=0 by decide]
  simp

theorem flightTime (f : GuardPier.Flight p w i j d) {k : Nat}
    (e : i=↑(post p j k)) :
    distance p (age 0 w)+(tick p w j+d)=post p j k+time p (rank j) := by
  have u := f.cross
  rw [GuardPier.pin,GuardPier.place,GuardPier.drift,e,GuardPier.sameTap] at u
  have m := deep p (show 25≤rank j by unfold rank;omega)
  omega

theorem alignedTime (f : GuardPier.Flight p w i j d) {k : Nat}
    (e : i=↑(post p j k)) : (startup p j+(tick p w j+d))%2=0 := by
  have v := flightTime f e
  have t := parity p (age 0 w)
  have m : post p j k%2=0 := by rw [GuardPier.post,Nat.mul_assoc];exact parity _ _
  unfold startup
  omega

theorem warmed (f : GuardPier.Flight p w i j d) {k : Nat}
    (e : i=↑(post p j k)) (g : span p+14≤rank j)
    (s : distance p (age 0 w)≤post p j k) :
    Warm p (actual (GuardPier.load p (age 0 w) i)) (tick p w j+d+1) := by
  have u := flightTime f e
  have z := deep p (show 25≤rank j by unfold rank;omega)
  have b : span p≤time p (rank j) := by omega
  obtain ⟨x,l⟩ := Nat.exists_eq_add_of_le
    (show distance p (age 0 w)≤post p j k by omega)
  have a : tick p w j+d=x+time p (rank j) := by omega
  rw [GuardPier.atRank] at l
  obtain ⟨m,r,t⟩ := GuardPier.high p (time p (rank j)+1-span p)
  have y := shifted p 0 (rank j) k
  rw [Nat.zero_add] at y
  refine ⟨m,r,?_⟩
  rw [actual,e,GuardPier.atRank,
      show tick p w j+d+1-span p+m=x+(time p (rank j)+1-span p+m) by omega,
      run_add,GuardPier.fromClock _ _ l.symm,
      (arriving p (show 25≤rank j by unfold rank;omega) y).1 _ (by unfold span at *;omega),
      view,Clock.zero]
  exact t

end Rule30.Copper.GuardLock
