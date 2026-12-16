import Rule30.CouplerFlareDates

/-! Interpret all changes on physical cells. Each trajectory
agrees with the original through the tick before the stated edit
and runs by Rule 30 alone between edits. -/
namespace Rule30.Coupler.FlareMark.Repeat
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk Ray.hop)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false


theorem zero (t : Nat) (x : Row) : modify 0 t x=x := by
  funext i
  rw [modify,Nat.zero_testBit,Bool.xor_false]

theorem single (k t : Nat) (x : Row) (i : Int) (l : 0<k) (h : edge t+↑k=i) :
    modify ((1:Nat) <<< k) t x=Flare.Copy.flip x i := by
  funext j
  rw [modify,Flare.Copy.flip,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem live (t : Nat) : history blank t=run (board 0 true) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [history,blank,zero,ih,run]

theorem uninterrupted (m : Nat → Nat) (k t : Nat) (h : ∀ j,k<j → j≤k+t → m j=0) :
    history m (k+t)=run (history m k) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [←Nat.add_assoc,history,h _ (by omega) (by omega),zero,ih
      (fun j l u => h j l (by omega)),run]

theorem common (m q : Nat → Nat) (t : Nat) (h : ∀ i≤t,m i=q i) :
    history m t=history q t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [history,history,h _ (Nat.le_refl _),ih (fun i l => h i (by omega))]

theorem changeAt (m q : Nat → Nat) (t k : Nat) (i : Int)
    (same : ∀ u<t,m u=q u) (h : 0<t) (l : 0<k) (e : edge t+↑k=i)
    (a : m t=(1:Nat) <<< k) (b : q t=0) :
    history m t=Flare.Copy.flip (history q t) i := by
  cases t with
  | zero => omega
  | succ t =>
    rw [history,history,a,b,zero,single _ _ _ _ l e,
      common m q t (fun u h => same u (by omega))]

theorem before (t : Nat) (l : t<1230) : history erase t=run (board 0 true) t :=
  (common erase blank t (by intro i h;rw [erase,if_neg (by omega),blank])).trans (live t)

theorem lost :
    history erase 1230=Flare.Copy.flip (run (board 0 true) 1230) 19 := by
  rw [←live]
  exact changeAt erase blank _ 15511 _
    (by intro i h;rw [erase,if_neg (by omega),blank]) (by decide) (by decide) rfl rfl rfl

theorem later (t : Nat) :
    history erase (1230+t)=run (history erase 1230) t :=
  uninterrupted _ _ _ (by intro i h _;rw [erase,if_neg (by omega)])

theorem altered :
    history early 170=Flare.Copy.flip (run (board 0 true) 170) 198 := by
  rw [←live]
  exact changeAt early blank _ 16750 _
    (by intro i h;rw [early,if_neg (by omega),blank]) (by decide) (by decide) rfl rfl rfl

theorem newHead (m : Nat → Nat) (t : Nat) (u : t=2878) (h : m t=0) :
    history (late m) t=Flare.Copy.flip (history m t) 2899 :=
  changeAt (late m) m t 16743 2899 (by intro i r;rw [late,if_neg (by omega)])
    (by omega) (by decide) (by unfold edge;omega) (by rw [late,if_pos u]) h

theorem second (m : Nat → Nat) (t : Nat) (h : t<2878) :
    history (late m) t=history m t :=
  common (late m) m t (by intro i l;rw [late,if_neg (by omega)])

end Rule30.Coupler.FlareMark.Repeat
