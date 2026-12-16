import Rule30.TagRelayApexBobbinDistaffSource
import Rule30.TagRelayApexSelvedgeFlip
import Rule30.TagRelayApexSpool

/-! One substitution on five-bit records. The input determines neither
the initial phase nor the final controller. The same triple of commands
processes B before and after P. -/
namespace Rule30.TagRelay.Apex.Bobbin.Distaff
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (P B copies)
open ForwardLoom.Bobbin.Fifo (Digit State phase)
open Sequence (size eval lay)
set_option Elab.async false
set_option maxHeartbeats 3000000

def bands : Nat → List Command
  | 0 => []
  | k+1 => command 10 :: command 10 :: command 10 :: bands k

def flush (k : Nat) := List.replicate k (command 15)
def post (s : Nat) := command 4 :: command 4 :: (bands s++flush 5)
def plan (r s : Nat) := Selvedge.Flip.plan (bands r) 6 (post s)

def compile : Word → List Command
  | false::false::false::true::false::w =>
      command 10 :: command 10 :: command 10 :: compile w
  | true::false::false::false::false::w =>
      command 6 :: command 4 :: command 4 :: compile w
  | _ => flush 5

theorem loaded (r s : Nat) : compile (input r s)=plan r s := by
  have a (n : Nat) (w : Word) : compile (copies B n++w)=bands n++compile w := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [copies,List.append_assoc]
      change command 10 :: command 10 :: command 10 :: compile (copies B n++w)=_
      rw [ih]
      rfl
  have z := a s []
  rw [List.append_nil] at z
  rw [input,List.append_assoc,a]
  change bands r++command 6::command 4::command 4::compile (copies B s)=_
  rw [z]
  rfl

def encoding := Selvedge.encode compile (fun _ => 3)
def Prepared (x : Row) (r s : Nat) := Selvedge.Installed x (plan r s) 3

theorem encoded (r s : Nat) : Prepared (encoding.row (input r s)) r s := by
  have a := Selvedge.encoded compile (fun _ => 3) (input r s)
  rw [loaded] at a
  exact a

theorem join (k n : Nat) : bands (k+n)=bands k++bands n := by
  induction k with
  | zero => rw [Nat.zero_add];rfl
  | succ k ih => rw [Nat.succ_add,bands,ih];rfl

theorem cost (k : Nat) : size (bands k)=52656*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bands,size,size,size,ih]
    change 17552+(17552+(17552+_))=_
    omega

def finish (r s : Nat) := 52656*(r+s)+141190

theorem duration (r s : Nat) : size (plan r s)=finish r s := by
  rw [plan,Selvedge.Flip.plan,Sequence.size_append,cost,size,post,size,size,
    Sequence.size_append,cost]
  change 52656*r+(17208+(17036+(17036+(52656*s+89910))))=_
  unfold finish
  omega

/-- The three five-cycles are disjoint. None contains phase five. -/
def cell (lane : Option Bool) (q : Digit) : Nibble :=
  match lane with
  | none => [3,14,2,13,11][q.val]!
  | some false => [1,10,12,6,7][q.val]!
  | some true => [9,4,8,15,0][q.val]!

theorem step (lane : Option Bool) (q : Digit) :
    turn 10 (turn 10 (turn 10 (cell lane q)))=cell lane (q+1) := by
  cases lane <;> decide +revert +kernel

theorem transit (lane : Option Bool) (q n : Nat) :
    eval (bands n) (cell lane (phase q))=cell lane (phase (q+n)) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [bands,eval,eval,eval]
    change eval (bands n) (turn 10 (turn 10 (turn 10 (cell lane (phase q)))))=_
    rw [step,←phase.add,ih,show q+1+n=q+(n+1) by omega]

theorem enter (r : Nat) : eval (bands r) 3=cell none (phase r) := by
  have h := transit none 0 r
  rw [Nat.zero_add] at h
  exact h

/-- The ordinary and complemented message select opposite lanes.
The write position is unchanged, even in the altered experiment. -/
def relay (b e : Bool) : Nibble :=
  let i := cell none (digit b)
  if e then HiddenTile.Holly.Home.Sixteen.phase (Apex.Flip.alternate i) 6 else turn 6 i

def sent (b e : Bool) := if e then !b else b

theorem transfer (b e : Bool) :
    relay b e≠5 ∧ turn 4 (relay b e)≠5 ∧
    turn 4 (turn 4 (relay b e))=cell (some (sent b e)) (digit b) := by
  decide +revert +kernel

def final (b : Bool) (j : Nat) := eval (flush j) (cell (some b) 0)

def residual (i : Nibble) : State :=
  match i.val with
  | 1 => ⟨0,[2]⟩
  | 0 => ⟨0,[1]⟩
  | 9 => ⟨0,[4]⟩
  | 11 => ⟨0,[2,3]⟩
  | 4 => ⟨0,[3,1]⟩
  | 12 => ⟨1,[1]⟩
  | 3 => ⟨1,[3]⟩
  | _ => ⟨2,[]⟩

theorem lastFive (b : Bool) (j : Fin 6) :
    residual (final b j.val)=Source.pops (fresh b) j.val ∧
    (final b j.val=5 ↔ b=true ∧ j.val=5) := by
  decide +revert +kernel

end Rule30.TagRelay.Apex.Bobbin.Distaff
