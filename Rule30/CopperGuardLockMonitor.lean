import Rule30.CopperGuardLockShift

/-!
Finite history at one site. Read ticks 1,2,... in order. Each
update discards one old bit. The first sample position can be
omitted to accommodate one optional tick of clock alignment.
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


abbrev Window (p : Program) := Fin (span p+1) → Option Bool
variable (p : Program)

def history (F : Film) (t : Nat) : Window p := fun k =>
  if k.val<t then some (F (t-k.val) 0) else none

def push (b : Bool) (W : Window p) : Window p := fun k =>
  if k.val=0 then some b else W ⟨k.val-1,by omega⟩

theorem update (F : Film) (t : Nat) :
    history p F (t+1)=push p (F (t+1) 0) (history p F t) := by
  funext k
  rw [history,push,history]
  split
  · rename_i e
    split
    · rename_i u
      rw [u,Nat.sub_zero]
    rename_i u
    rw [if_pos (by dsimp;omega),show t-(⟨k.val-1,by omega⟩ : Fin (span p+1)).val=t+1-k.val
      by dsimp;omega]
  rename_i e
  rw [if_neg (by omega),if_neg (by dsimp;omega)]

def back (W : Window p) (n : Nat) := W ⟨min n (span p),by omega⟩

def check (W : Window p) : Bool :=
  (back p W (span p)).isSome &&
  ((List.range 11).any (fun k => back p W (span p-k)==some true)) &&
  decide (back p W 0≠back p W 11)

theorem get {t n : Nat} (F : Film) (a : n≤span p) (l : n<t) :
    back p (history p F t) n=some (F (t-n) 0) := by
  simp [back,history,Nat.min_eq_left a,l]

theorem checked (F : Film) (t : Nat) :
    check p (history p F t)=true ↔ span p<t ∧ Bell p F t := by
  have n : 22≤span p := by unfold span;omega
  by_cases e : span p<t
  · rw [check,get _ _ (Nat.le_refl _) e,get _ _ (show 0≤span p by omega) (by omega),
        get _ _ (show 11≤span p by omega) (by omega)]
    simp only [Bool.and_eq_true,Option.isSome_some,List.any_eq_true,List.mem_range,
      beq_iff_eq,decide_eq_true_eq,ne_eq,Option.some.injEq,Nat.sub_zero,
      e,true_and,Bell,Nat.le_of_lt e,Warm]
    apply and_congr_left'
    apply exists_congr
    intro k
    exact and_congr_right fun a => by
      rw [get _ _ (Nat.sub_le _ _) (by omega),show t-(span p-k)=t-span p+k by omega,
          Option.some.injEq]
  have m : back p (history p F t) (span p)=none := by simp [back,history,e]
  simp [check,e,m]

end Rule30.Copper.GuardLock
