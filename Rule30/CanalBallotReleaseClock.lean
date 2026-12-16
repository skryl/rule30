import Rule30.CanalBallotReleaseRead

/-! All nonhalting rows carry the same two-cell clock after
the last transient. From command 26 on, a single fixed pair of
cells gives every future reading. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release
open Pending (Seed path admissible)
open Meter.Thirteen.Cycle (slot solo pair)
set_option Elab.async false

variable {x : Row} {b : Int} {p q c u v : Bool} {t k n : Nat}

def date (k : Nat) := if k<26 then tick k else
  270+13*((k-26)/3)+(if (k-26)%3=0 then 0 else if (k-26)%3=1 then 2 else 3)

def clockTape (x : Row) (s : Int) := slot (!x s) (x s) ++ [x (s-1)]
def read (y : Nat → Row) (b : Int) (k : Nat) :=
  if k<26 then sample y b k else clockTape (y (date k)) (b-41)

theorem increasing (k : Nat) : date k<date (k+1) := by
  by_cases g : k<26
  · exact (show ∀j : Fin 26,date j.val<date (j.val+1) by decide) ⟨k,g⟩
  unfold date
  repeat' first | omega | split

theorem fixed (h : Seed x b p q c) (a : admissible u v=true)
    (r : Pending.active p q c u v=false) (t : Nat) :
    Lower (path x (b-41) u v t) (b-41) (12+t) := by
  induction t with
  | zero =>
    exact (Junction.seenOf h.begin).1
  | succ t ih =>
    have z := h.deny a r 0 t
    rw [show b-41-41*↑(0:Nat)=b-41 by omega] at z
    have g := ih.next z
    intro i
    rw [Pending.step _ _ _ _ _ (by omega),←Nat.add_assoc]
    exact g i

theorem readCell (h : Lower x b (12+t)) :
    clockTape x b=slot (!ground (12+t) 0) (ground (12+t) 0) ++ [ground (12+t) 1] := by
  have g := h 0
  simp at g
  rw [clockTape,g,show b-1=b-↑(1:Nat) by omega,h 1]

theorem suffix (h : Seed x b p q c) (a : admissible u v=true)
    (r : Pending.active p q c u v=false) (l : 26≤k) :
    read (path x (b-41) u v) b k=(expected p q c u v k).tape := by
  let n := (k-26)/3
  obtain ⟨i,j,f⟩ := cycle r n
  rw [read,if_neg (by omega),readCell (fixed h a r _)]
  have w : date k=270+13*n+(if (k-26)%3=0 then 0 else if (k-26)%3=1 then 2 else 3) :=
    if_neg (by omega)
  unfold ground field
  by_cases z : (k-26)%3=0
  · rw [show (12+date k)%13=9 by rw [w,if_pos z];omega,
      show k=26+3*n by unfold n;omega,i]
    decide +kernel
  by_cases g : (k-26)%3=1
  · rw [show (12+date k)%13=11 by rw [w,if_neg z,if_pos g];omega,
      show k=27+3*n by unfold n;omega,j]
    decide +kernel
  rw [show (12+date k)%13=12 by rw [w,if_neg z,if_neg g];omega,
    show k=28+3*n by unfold n;omega,f]
  decide +kernel

theorem display (h : Seed x b p q c) (a : admissible u v=true)
    (k : Nat) (d : Covers p q c u v k) :
    read (path x (b-41) u v) b k=(expected p q c u v k).tape := by
  by_cases l : k<26
  · rw [read,if_pos l]
    exact finite h a d l
  exact suffix h a (d.resolve_left (by omega)) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release
