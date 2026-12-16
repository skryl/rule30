import Rule30.WatchHeadCanalUnisonResult

/-! The launch condition is essential. Every apparent empty row
at a sufficiently late address also occurs on every live input in
the same moving clock, including the complete future in that frame. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
open Compass.Pulse (Word)
open Fast (Clock)
open Ruler (frame)

variable (q : Clock)

def candidate (w : Word) (k : Nat) := 2^(3*k)-Queue.launch 0 w

theorem aligned (w : Word) {k : Nat} (h : w.length≤k) :
    Queue.launch 0 w+candidate w k=2^(3*k) := by
  apply Nat.add_sub_of_le
  apply Nat.le_trans (Queue.range 0 w).2
  exact Nat.pow_le_pow_right (by decide) (by unfold Queue.limit;omega)

theorem reading (w : Word) {k : Nat} (h : w.length≤k) :
    (start w q).row (candidate w k)=q.row (2^(3*k)) := by
  rw [start,Flare.Focus.aged,aligned _ h]

theorem before (p : CTS.Program) (w : Word) {k : Nat} (h : w.length≤k)
    (l : tapeAt p w k≠[]) : candidate w k<elapsed p w k := by
  have e := aligned w h
  have f := absolute p w k
  have g : 2^(3*k)<date p w k := by
    rw [date,Queue.formula]
    rw [Nat.mul_succ]
    suffices 0<2^(3*k)*Queue.body (tapeAt p w k) by omega
    apply Nat.mul_pos (Nat.two_pow_pos _)
    cases r : tapeAt p w k with
    | nil => contradiction
    | cons b v => rw [Queue.body];omega
  omega

theorem ghost (p : CTS.Program) (a b : Word) {k : Nat} (l : b.length≤k)
    (h : tapeAt p a k=[]) (t : Nat) :
    frame ((start b q).row (candidate b k)) t=
    frame ((start a q).row (elapsed p a k)) t := by
  rw [reading q b l,start,Flare.Focus.aged,absolute,date,h,Queue.vacant]

theorem two (k : Nat) (l : 23≤k) :
    let a := input [false,false]
    let b := input [true,true]
    tapeAt bobbin a k=[] ∧ tapeAt bobbin b k≠[] ∧
    candidate b k<elapsed bobbin b k ∧
    (∀t,frame ((start b q).row (candidate b k)) t=
        frame ((start a q).row (elapsed bobbin a k)) t) := by
  let a := input [false,false]
  let b := input [true,true]
  have n : b.length≤k := Nat.le_trans (by decide : (input [true,true]).length≤23) l
  have e : tapeAt bobbin a k=[] :=
    (ForwardLoom.Bobbin.Logic.exact false false k).mpr ⟨by simp,by simpa using l⟩
  have f : tapeAt bobbin b k≠[] := ForwardLoom.Bobbin.Logic.forever k
  exact ⟨e,f,before _ _ n f,ghost q bobbin a b n e⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
