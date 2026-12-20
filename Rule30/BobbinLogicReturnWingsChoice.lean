import Rule30.BobbinLogicReturnWingsClear
import Rule30.BobbinLogicReturnCompareRaw

/-! A two-address read decides what executes next on the same binary
source orbit. The right clock and both programs are chosen independently
of the starting counter values. No output monitor supplies commands. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Choice
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends)
set_option Elab.async false

theorem execute {b : Bool} {m n : Nat} (e : Address m n b) (f : Bool → State) :
    turns ⟨3,Tap.fields m n ++ dispatch f⟩ 33=f b := by
  have h := (drain e).join (release b f)
  have g := Scale.closes (a:=Tap.fields m n ++ dispatch f) (i:=flow b)
    (p:=3) (q:=(f b).write) (by rw [h.1,flow,List.cons_append,List.append_assoc])
  rw [h.2,show (flow b).length=33 by cases b <;> rfl] at g
  exact g

def time (k : Nat) := 6*k+4+33
def program (k : Nat) (f : Bool → Word) :=
  Tap.install k (dispatch fun b => scan 0 (f b))
def input (k m n : Nat) (f : Bool → Word) := tape m n (program k f)
def Hits (k m n : Nat) (b : Bool) := Address (m+3*k+3) (n+3*k) b

variable {b : Bool} {k m n : Nat}

theorem selected (e : Hits k m n b) (f : Bool → Word) :
    let w := input k m n f
    read w (stamp w (time k))=scan 0 (f b) := by
  dsimp only
  rw [Fifo.exact,input,tape,Energy.install,time,turns.add]
  change turns (turns (board m n (program k f)) _) _=_
  rw [program,Tap.delivered]
  exact execute e _

theorem following (e : Hits k m n b) (f : Bool → Word) :
    let w := input k m n f
    Compare.together w (f b) (stamp w (time k+1)) (stamp (f b) 1) := by
  dsimp only
  apply Compare.meet (j:=0)
  exact selected e f

theorem halt (e : Hits k m n b) (f : Bool → Word) :
    (∃t,line source (input k m n f) t=[]) ↔ ∃t,line source (f b) t=[] := by
  have g := selected e f
  dsimp only at g
  rw [Fifo.halt,Fifo.halt,Depth.drop _ (time k),←Fifo.exact,g]

/-- Keeping clock and programs fixed, changing the counts can select either address. -/
theorem available (k : Nat) (b : Bool) : ∃m n,Hits k m n b := by
  refine ⟨2*k+x b+2,2*k+y b,?_⟩
  unfold Hits Address
  cases b <;> simp only [x,y,Bool.false_eq_true,if_false,if_true] <;> omega

/-- With no initial counter units, one full growth period switches the branch. -/
theorem generated : Hits 0 0 0 false ∧ Hits 1 0 0 true := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Choice
