import Rule30.TransitSweepRoute
import Rule30.TransitLinkTape

/-!
The raw pair D,B determines a slot and hence the time to the next
gate. For that pair, the entire remaining word beginning with C
undergoes a unitriangular permutation. Both maps are effective on
every finite prefix, including on words not indexed by a launch.
-/
namespace Rule30.Transit.Sweep
open Arithmetic (Tape Transform Agree Unitriangular)
open Ruler.Tapped.Flow (Bits Digital)
open Link (push)
open Post (convert decode)

def slot (d : Device) (n : Nat) (a b : Bool) :=
  decode (bank d n) (push a (push b fun _ => false)) 2

def elapsed (d : Device) (n : Nat) (a b : Bool) :=
  duration d n (slot d n a b)

def before (d : Device) (n r : Nat) : Bits :=
  fun u k => bank d n (r+4*u) (k+2)

def after (d : Device) (n r : Nat) : Bits :=
  fun u => bank d (n+1) (u+correction d n r)

def branch (d : Device) (n : Nat) (a b : Bool) : Transform :=
  convert (before d n (slot d n a b)) (after d n (slot d n a b))

def restore (d : Device) (n : Nat) (a b : Bool) : Transform :=
  convert (after d n (slot d n a b)) (before d n (slot d n a b))

def drop (w : Tape) : Tape := fun i => w (i+2)
def action (d : Device) (n : Nat) : Transform :=
  fun w => branch d n (w 0) (w 1) (drop w)

variable (d : Device) (n q r : Nat) (a b : Bool)

theorem slot.small : slot d n a b<4 := Ruler.Tapped.Flow.small ..

theorem slot.read (u : Nat) :
    let w := bank d n (slot d n a b+4*u)
    w 0=a ∧ w 1=b := by
  let r := slot d n a b
  have v := bank.digital d n
  have k (j : Nat) (lt : j<2) :
      bank d n (r+4*u) j=push a (push b fun _ => false) j :=
    (v.stable lt r u).trans (decode.reads v _ _ _ lt)
  exact ⟨k 0 (by decide),k 1 (by decide)⟩

theorem slot.current :
    slot d n (bank d n q 0) (bank d n q 1)=q%4 := by
  rw [slot,← show decode (bank d n) (bank d n q) 2=q%4 from
    decode.current (bank.digital d n) 2 q]
  apply decode.same
  intro j l
  rcases show j=0 ∨ j=1 by omega with rfl|rfl <;> rfl

theorem selected :
    moment d (n+1) (route d n q)=
      moment d n q+elapsed d n (bank d n q 0) (bank d n q 1) := by
  rw [elapsed,slot.current,timing]

theorem before.digital : Digital (before d n r) := by
  intro k u
  unfold before
  rw [Nat.mul_add,← Nat.add_assoc,show 4*2^k=2^(k+2) by
    rw [Nat.pow_add,Nat.mul_comm]]
  exact bank.digital d n _ _

theorem after.digital : Digital (after d n r) := by
  intro k u
  unfold after
  rw [Nat.add_right_comm]
  exact bank.digital d _ _ _

theorem branch.unit : Unitriangular (branch d n a b) :=
  convert.unit (before.digital d n _) (after.digital d n _)

theorem restore.unit : Unitriangular (restore d n a b) :=
  convert.unit (after.digital d n _) (before.digital d n _)

theorem undo (w : Tape) :
    restore d n a b (branch d n a b w)=w ∧ branch d n a b (restore d n a b w)=w :=
  ⟨convert.undo (before.digital d n _) (after.digital d n _) w,
    convert.undo (after.digital d n _) (before.digital d n _) w⟩

theorem simulates :
    action d n (bank d n q)=bank d (n+1) (route d n q) := by
  have e : drop (bank d n q)=before d n (q%4) (q/4) := by
    funext j
    rw [drop,before,Nat.mod_add_div]
  rw [action,branch,slot.current,e,convert.spec (before.digital d n _) (after.digital d n _)]
  rfl

theorem branch.head (w : Tape) :
    branch d n a b w 0=(gate d n).apply a b (w 0) := by
  let r := slot d n a b
  let u := decode (before d n r) w 1
  have lo : Agree 1 (before d n r u) w := decode.reads (before.digital d n _) _ _
  have eq := (branch.unit d n a b).preserve lo 0 (by decide)
  unfold branch at eq
  rw [convert.spec (before.digital d n _) (after.digital d n _)] at eq
  have e : branch d n a b w 0=output d n (r+4*u) :=
    eq.symm.trans (pass.block d n r u)
  obtain ⟨p,q⟩ := slot.read d n a b u
  rw [e,toffoli,p,q]
  exact congrArg _ (lo 0 (by decide))

end Rule30.Transit.Sweep
