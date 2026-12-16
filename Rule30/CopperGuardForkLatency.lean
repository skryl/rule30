import Rule30.CopperGuardForkMount

/-!
A bounded post-drain latency. For every nonempty source input,
the low alarm is on the first empty tick or at most 128 ticks
later, regardless of program, tape length or appointment date.
-/
namespace Rule30.Copper.GuardFork
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program)
open Queue.Binary (age body)
open Watched (alarm)

variable (p : Program) (w : Word)

theorem duration :
    whenAt p w false (stop p w)=(socket p w).tick+(socket p w).allowance := by
  let c := (socket p w).sender (input p w false)
  have e := (Queue.Binary.reaches (c:=c) rfl (low p w)).2.1
  change age 0 (input p w false)+stamp p w false (stop p w)=
    age (stop p w) (current p w false (stop p w)).tape at e
  rw [show (current p w false (stop p w)).tape=[] from empty p w] at e
  have z := Queue.Binary.earlier ((socket p w).loaded (input p w false)) (w:=input p w false)
    rfl (low p w) (i:=index p w) (by unfold stop send cycle;omega)
  change stamp p w false (index p w)<stamp p w false (stop p w) at z
  rw [sync] at z
  change (socket p w).period*stamp p w false (stop p w)=
    (socket p w).period*delay p w+(socket p w).period*residual p w
  rw [←Nat.mul_add]
  apply congrArg ((socket p w).period*·)
  unfold residual
  have := launch p w false
  omega

theorem timely : whenAt p w false (stop p w)≤(socket p w).due := by
  rw [duration];exact (socket p w).timely

theorem margin (a : w≠[]) :
    256*age (index p w) (output p w false)≤age (stop p w) [] := by
  have h := (Queue.Binary.bounds (output p w false)).2
  rw [lengthOutput] at h
  have u : 2*body (output p w false)+5≤2^(cycle p w+1+2) := by
    rw [Nat.pow_add _ _ 2]
    have := Nat.two_pow_pos (cycle p w+1)
    omega
  have r := Nat.mul_le_mul_left (2^index p w) u
  rw [←Nat.pow_add] at r
  have v : w.length≠0 := fun e => a (List.length_eq_zero_iff.mp e)
  have z := Nat.pow_le_pow_right (show 0<(2:Nat) by decide)
    (show index p w+(cycle p w+1+2)+8≤stop p w by unfold stop send;omega)
  rw [Nat.pow_add _ _ 8] at z
  change 256*(2^index p w*(2*body (output p w false)+5))≤2^stop p w*5
  omega

theorem close (a : w≠[]) :
    (socket p w).due<whenAt p w false (stop p w)+129 := by
  rw [duration]
  apply (socket p w).close
  have h : 129*delay p w+201≤residual p w := by
    have h := margin p w a
    have l := launch p w false
    have g : 5≤age 0 (input p w false) := by simp [age]
    unfold residual
    omega
  have e := Nat.mul_le_mul_left (socket p w).period h
  rw [Nat.mul_add,Nat.mul_left_comm _ 129] at e
  have g : 0<(socket p w).period := Nat.two_pow_pos _
  change 129*((socket p w).period*delay p w+1)+72≤(socket p w).period*residual p w
  omega

theorem interval (a : w≠[]) :
    ∃ d≤128, Watched.Control.First (initial p w false) (whenAt p w false (stop p w)+d) := by
  have h := timely p w
  have l := close p w a
  refine ⟨(socket p w).due-whenAt p w false (stop p w),by omega,?_⟩
  rw [Nat.add_sub_of_le h]
  exact report p w

end Rule30.Copper.GuardFork
