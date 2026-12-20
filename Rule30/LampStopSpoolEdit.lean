import Rule30.LampStopSpoolGate

/-!
A single-cell diagnostic two ticks before the relay launch. On
every input the only difference a tick later is at the adjacent
site. Its return changes the relay response, without any effects
on the earlier oscillator, or its preparation at release.
-/
namespace Rule30.LampStop.Spool
open TrackSpool.Cross
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control.Seven.Edge.Sound hiding time lower
set_option Elab.async false
set_option maxHeartbeats 3500000

def flip (x : Row) (j : Int) : Row := fun i => if i=j then !x i else x i

variable {x : Row} {f : Int} {p : Bool} {r d s : Nat} {bs : Word}

theorem exactly (x : Row) (f i : Int) : flip x f i≠x i ↔ i=f := by
  by_cases q : i=f
  · simp [flip,q]
  simp [flip,q]

theorem single (h : stored x f p) :
    step (flip x f)=flip (step x) (f+1) := by
  funext i
  by_cases u : i=f+1
  · rw [u,flip,if_pos rfl,step,step,show f+1-1=f by omega,flip,flip,flip,
      if_pos rfl,if_neg (by omega),if_neg (by omega)]
    simp [localRule]
  rw [flip,if_neg u,step,step,flip,if_neg (by omega)]
  by_cases v : i=f
  · subst i
    rw [flip,flip,if_pos rfl,if_neg (by omega),h.2.2.2.1]
    simp [localRule]
  rw [flip,if_neg v,flip]
  split
  · rw [show i=f-1 by omega,h.2.1];simp [localRule]
  rfl

theorem backward (h : stored x f p) :
    (∀ i<f,step (step (flip x f)) i=step (step x) i) ∧
    step (step (flip x f)) f=(!p) := by
  rw [single h]
  constructor
  · intro i l
    rw [step,step,flip,flip,flip,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have b := clear h
  rw [step,flip,flip,flip,if_neg (by omega),if_neg (by omega),if_pos rfl,
    b.1,b.2.1,b.2.2]
  cases p <;> decide

def edited (x : Row) (t : Nat) : Nat → Row := fun i =>
  if i<t-2 then run x i else run (flip (run x (t-2)) (mouth t)) (i-(t-2))

theorem here (x : Row) (t : Nat) :
    edited x t (t-2)=flip (run x (t-2)) (mouth t) := by
  rw [edited,if_neg (by omega),Nat.sub_self,run]

theorem neighbor (h : stored (run x (s-2)) (mouth s) p) (m : 2≤s) :
    edited x s (s-1)=flip (run x (s-1)) (mouth s+1) := by
  rw [edited,if_neg (by omega),show s-1-(s-2)=1 by omega]
  change step (flip (run x (s-2)) (mouth s))=_
  rw [single h,←run,Nat.succ_eq_add_one,show s-2+1=s-1 by omega]

theorem release (h : stored (run x (s-2)) (mouth s) p) (m : 2≤s) :
    (∀i<mouth s,edited x s s i=run x s i) ∧ edited x s s (mouth s)=(!p) := by
  have b := backward h
  have y : step (step (run x (s-2)))=run x s := by
    rw [←run,←run,Nat.succ_eq_add_one,
      show s-2+1+1=s by omega]
  rw [y] at b
  rw [edited,if_neg (by omega),show s-(s-2)=2 by omega]
  exact b

theorem follows (x : Row) (t i : Nat) (u : t≤i) :
    edited x t i=run (edited x t t) (i-t) := by
  rw [edited,if_neg (by omega),edited,if_neg (by omega),←run_add,
    show t-(t-2)+(i-t)=i-(t-2) by omega]

private theorem before (h : stored (run x (s-2)) (mouth s) p) (m : 2≤s) (j : Nat) (l : j<s) :
    face (edited x s j)=face (run x j) := by
  have t : 0<mouth s := by have y := location s;unfold ray at y;omega
  by_cases q : j<s-2
  · rw [edited,if_pos q]
  rcases show j=s-2 ∨ j=s-1 by omega with rfl|rfl
  · rw [here]
    simp [face,flip,show (-3:Int)≠mouth s by omega,show (-2:Int)≠mouth s by omega,
      show (-1:Int)≠mouth s by omega,show (0:Int)≠mouth s by omega]
  rw [neighbor h m]
  simp [face,flip,show (-3:Int)≠mouth s+1 by omega,show (-2:Int)≠mouth s+1 by omega,
    show (-1:Int)≠mouth s+1 by omega,show (0:Int)≠mouth s+1 by omega]

theorem change (r d : Nat) (bs : Word) (l : order r bs≤d) :
    let x := board r d bs
    let t := time d
    let y := edited x t
    y (t-1)=flip (run x (t-1)) (mouth t+1) ∧
    (∀ i<mouth t,y t i=run x t i) ∧
    Shell.Input (y t) (Shell.base t 0) (!even bs) := by
  have u := (memory r d bs l).2.1
  have m : 2≤time d := by have := later d;have := Nat.two_pow_pos d;omega
  have q := release u m
  exact ⟨neighbor u m,q.1,(Shell.same (arrival r d bs l).1 q.1).1,q.2⟩

/-- Compare to the ordinary 'date' theorem. Both answers reverse
for arbitrary length, including every tick before the edit. -/
theorem switched (r d : Nat) (bs : Word) (l : order r bs≤d) :
    let x := board r d bs
    let t := time d
    let y := edited x t
    (bs.count false%2=0 → ∀i,face (y i)=beat i) ∧
    (bs.count false%2=1 → alarmBit.fires (y (130*t+961)) ∧
      ∀ i<130*t+961,face (y i)=beat i) := by
  have m : 2≤time d := by have := later d;have := Nat.two_pow_pos d;omega
  have a := (change r d bs l).2.2
  have u := (memory r d bs l).2.1
  have v := date r d bs l
  have q := before u m
  dsimp only
  constructor
  · intro e i
    rw [even,decide_eq_true e,Bool.not_true] at a
    by_cases g : i<time d
    · rw [q i g,(v.1 e).before _ (by omega)]
    rw [follows _ _ _ (by omega),Shell.kept a,Nat.add_sub_of_le (by omega)]
  intro e
  rw [even,decide_eq_false (by omega),Bool.not_false] at a
  have z := Shell.changed a
  rw [show Shell.date (time d) 0=130*time d+961 from rfl] at z
  refine ⟨?_,?_⟩
  · rw [follows _ _ _ (by omega)];exact z.1
  intro i w
  by_cases g : i<time d
  · rw [q i g,v.2 e]
  rw [follows _ _ _ (by omega),z.2 _ (by omega),Nat.add_sub_of_le (by omega)]

theorem reversal (r d : Nat) (bs : Word) (l : order r bs≤d) :
    (∃ i,alarmBit.fires (edited (board r d bs) (time d) i)) ↔
      ¬alarmBit.eventually (board r d bs) := by
  rw [verdict r d bs l]
  obtain ⟨a,b⟩ := switched r d bs l
  constructor
  · rintro ⟨i,g⟩ h
    exact ordinary i ((a h i).symm.trans ((alarmBit_iff _).mp g))
  intro h
  exact ⟨_,(b (by omega)).1⟩

end Rule30.LampStop.Spool
