import Rule30.BobbinLogicReturnCyclerDoublerRun

/-! A live operand writes the command used by the following pass.
No phase choice is made by the installer. Two copies of the same
address-zero clock suffice. The populations entering and leaving
the test have exactly the same high-position format. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Doubler
open Action (rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

def middle : Tape := [0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,3,0,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,0]

theorem front : Sends (path 0) [0,0] middle unit := by
  apply Reel.sound
  decide +kernel

theorem core : Sends middle [1] middle unit := by
  apply Reel.sound
  decide +kernel

theorem rear : Sends middle [0,0,0] (path 0) (rep unit 4 ++ sample) := by
  apply Reel.sound
  decide +kernel

def pilot (s : Nat) : Tape := [0,0]++rep [1] s++[0,0,0]
def issue (s : Nat) : Tape := rep unit (5+s)++sample

theorem prepare (s : Nat) :
    Sends (path 0) (pilot s) (path 0) (issue s) := by
  have h := (front.join (Scale.copies core s)).join rear
  rw [issue,show 5+s=1+s+4 by omega,Action.rep.add,Action.rep.add,
    show rep unit 1=unit by rfl,List.append_assoc _ _ sample]
  exact h

def index (s : Nat) : Digit := ⟨s%5, Nat.mod_lt _ (by decide)⟩

theorem next (i : Digit) (s : Nat) : index ((i+1).val+s)=index (i.val+(s+1)) := by
  have a : (i+1).val=(i.val+1)%5 := rfl
  apply Fin.ext
  simp only [index,a]
  omega

theorem tape (i : Digit) (s : Nat) :
    Sends (path i) (rep unit s) (path (index (i.val+s))) (rep gate ((i.val+s)/5)) := by
  induction s generalizing i with
  | zero =>
    have z : index (i.val+0)=i := by apply Fin.ext; simp [index,Nat.mod_eq_of_lt i.isLt]
    rw [z,show (i.val+0)/5=0 by omega,rep,rep]
    exact Sends.empty _
  | succ s ih =>
    have h := (pass i).join (ih (i+1))
    rw [next] at h
    have a : (i+1).val=(i.val+1)%5 := rfl
    rw [rep]
    by_cases e : i=4
    · rw [if_pos e] at h
      have z : (i.val+(s+1))/5=((i+1).val+s)/5+1 := by rw [a,e]; change (4+(s+1))/5=(0+s)/5+1;omega
      rw [z,rep]
      exact h
    · rw [if_neg e,List.nil_append] at h
      have z : (i.val+(s+1))/5=((i+1).val+s)/5 := by
        have u : i.val≠4 := fun d => e (Fin.ext d)
        rw [a];omega
      rw [z]
      exact h

def bonus (i : Digit) := if i=4 then 1 else 0
def added (i : Digit) (s : Nat) := (i.val+s)/5+1+bonus (index (i.val+s))

theorem fire (i : Digit) (s : Nat) :
    Sends (path i) (issue s) (path (index (i.val+s))) (rep gate (added i s)) := by
  have h := tape i (5+s)
  have a : index (i.val+(5+s))=index (i.val+s) := by
    apply Fin.ext
    simp only [index];omega
  rw [a,show (i.val+(5+s))/5=(i.val+s)/5+1 by omega] at h
  have g := h.join (analyze (index (i.val+s)))
  rw [added,Action.rep.add,bonus]
  by_cases e : index (i.val+s)=4
  · rw [if_pos e] at g ⊢
    exact g
  · rw [if_neg e] at g ⊢
    exact g

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Doubler
