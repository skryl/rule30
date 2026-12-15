import Rule30.WatchHeadCanalDockClock

/-! One compulsory write precedes every trial. The data bits
are all phase-one commands, separated by phase-zero misses. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
open Compass.Pulse (Word)
open Age.Writes (prog goal last)

def data : Bool → Word → Word
  | _,[] => []
  | a,b::w => a::b::data false w
def zeros (k : Nat) := List.replicate k false
def input (n : Nat) (w : Word) := data true w++zeros n
def prior (j : Nat) := true::zeros (2*j)
def source (n : Nat) (w : Word) := CTS.initial prog (input n w)
def marked (n : Nat) (w : Word) := Halts CTS.next goal.marked (source n w)

theorem size (a : Bool) (w : Word) : (data a w).length=2*w.length := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih => simp [data,ih];omega

theorem length (n : Nat) (w : Word) : (input n w).length=2*w.length+n := by
  simp [input,size,zeros]

theorem priorSize (j : Nat) : (prior j).length=2*j+1 := by simp [prior,zeros]

theorem recover (w : Word) (a : Bool) : Sync.recover (data a w)=w := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih => rw [data,Sync.recover,ih]

variable {w : Word} {j : Nat}

private theorem splitData (a : Bool) (h : Grid.ready w j) (l : j<w.length) :
    ∃ b v, w[j]?=some b ∧ data a w=(a::zeros (2*j))++b::v := by
  induction j generalizing w a with
  | zero =>
    cases w with
    | nil => contradiction
    | cons b w => exact ⟨b,data false w,rfl,rfl⟩
  | succ j ih =>
    cases w with
    | nil => contradiction
    | cons b w =>
      cases b
      · have r : Grid.ready w j := fun i q => Nat.le_of_succ_le_succ (h _ (.tail q))
        obtain ⟨b,v,p,g⟩ := ih false r (by simpa using l)
        refine ⟨b,v,p,?_⟩
        rw [data,g,show 2*(j+1)=2*j+1+1 by omega,zeros,zeros,List.replicate_succ,List.replicate_succ]
        rfl
      have := h 0 (.head w)
      omega

theorem splitAt (n : Nat) (h : Grid.ready w j) (l : j<w.length) :
    ∃ b v, w[j]?=some b ∧ input n w=prior j++b::v := by
  obtain ⟨b,v,r,g⟩ := splitData true h l
  exact ⟨b,v++zeros n,r,by rw [input,g,List.append_assoc];rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
