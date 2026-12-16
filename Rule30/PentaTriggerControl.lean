import Rule30.PentaTriggerCausal
import Rule30.PentaCM

namespace Rule30.Penta.Trigger
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin.Fifo (scan phase)
set_option Elab.async false
variable {P u v w a b i j : Tape} {q : Bool} {k n : Nat}

open DoubleRelay.Bobbin
set_option maxHeartbeats 1000000

structure Job where
  code : Two.CM.Table
  state : Two.CM.State

def finishes (j : Job) := Two.CM.Terminates j.code j.state
def payload := Five.payload Universal.program
def encode (j : Job) :=
  Five.digits Universal.program (Fixed.start (Universal.number
    (Two.CM.program j.code) (Two.CM.start j.code j.state)))

theorem branch (j : Job) : drains payload ⟨0,encode j⟩ ↔ finishes j :=
  (Binary.correct payload (encode j)).symm.trans (CM.terminates j.code j.state)

def data (l r : Job) (q : Bool) (k : Nat) := input q (encode l) (encode r) k
def row (l r : Job) (q : Bool) (k : Nat) := Observer.row Fixed.source (data l r q k)

variable (l r : Job) (q : Bool) (k : Nat)

theorem oneSite (i : Int) :
    row l r false k i≠row l r true k i ↔ i=2 := single ..

theorem chooseJob :
    Halts CTS.next CTS.halted (CTS.initial Fixed.source (data l r q k)) ↔
      finishes (if q then r else l) := by
  apply (result payload (encode l) (encode r) q k).trans
  cases q <;> exact branch _

theorem detected :
    Observer.permanent Fixed.source Fixed.source (data l r q k) ↔
      finishes (if q then r else l) :=
  (Observer.permanent_iff ..).trans (chooseJob l r q k)


theorem laterRead (n : Nat) (a : n≤k) :
    let m := date payload (encode l) (encode r) q k (n+1)
    let z := data l r q k
    let t := Observer.headDate Fixed.source Fixed.source z m
    let i := Observer.headSite Fixed.source Fixed.source z m
    n+1<t ∧ run (row l r q k) t i=q :=
  read Fixed.source payload (encode l) (encode r) q k n a

/-- At any of the k+1 generated choices the source holds the selected
bit. Changing just this head in the tag machine selects the other job.
The physical observation above uses an unedited Rule 30 orbit. -/
theorem cause (n : Nat) (a : n≤k) :
    ∃m tail,n<m ∧
      iterateSource CTS.next (CTS.initial Fixed.source (data l r q k)) m=
        event payload (destination (k-n)) q tail ∧
      ∀b : Bool,Halts CTS.next CTS.halted
        (event payload (destination (k-n)) b tail) ↔ finishes (if b then r else l) := by
  obtain ⟨tail,e⟩ := produced payload (encode l) (encode r) q k n a
  refine ⟨date payload (encode l) (encode r) q k (n+1),tail,
    bound _ _ _ _ _ _ a,e,?_⟩
  intro b
  have z := congrArg CTS.Config.tape e
  apply (realign ..).trans
  apply (switch (P:=payload) (q:=q) (u:=encode l) (v:=encode r) b a z).trans
  cases b <;> exact branch _

end Rule30.Penta.Trigger
