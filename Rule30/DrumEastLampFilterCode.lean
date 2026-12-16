import Rule30.DrumEastLampFilterGuard

/-! Any prescribed set of states can be selected by one fixed observer.
The live pair is reversibly relabelled so the selected states come
first. A single display instruction encodes the size of the set. -/
namespace Rule30.DrumEast.Lamp.Branch.Filter
open Stream.Logic (op pairTable allPairs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 10000000

abbrev Masks := Nat → Gate.Op

def number (q : Pair) := 2*q.1.toNat+q.2.toNat
def count (m : Gate.Op) (k : Nat) := ((List.range k).filter (fun i => m.val.testBit i)).length

def permute (m : Gate.Op) (q : Pair) : Pair :=
  let i := number q
  let n := count m i
  let r := if m.val.testBit i then n else count m 4+(i-n)
  (decide (2≤r),r%2==1)

def header (m : Gate.Op) : Nat × Bool :=
  match count m 4 with
  | 0 => (12,false)
  | 1 => (16,false)
  | 2 => (16,true)
  | 3 => (6,false)
  | _ => (9,false)

def oneOrTwo (c a b : Bool) := !a && (c || !b)
def three (a b : Bool) := !a || b

def active (u : Nat × Bool) (q : Pair) :=
  if u.1=16 then oneOrTwo u.2 q.1 q.2
  else if u.1=6 then three q.2 (xor q.1 q.2)
  else u.1==9

def shown (m : Gate.Op) (q : Pair) :=
  step (header m).1 (header m).2 (permute m q)

def restore (m : Gate.Op) (d : Bool) (x y : Bool) : Pair :=
  let r : Pair := (xor (xor y x) d,x)
  if shown m (false,false)=r then (false,false)
  else if shown m (false,true)=r then (false,true)
  else if shown m (true,false)=r then (true,false)
  else (true,true)

theorem selected : ∀m a b,
    active (header m) (permute m (a,b))=Gate.result m a b := by decide +kernel

theorem reversible : ∀m d a b,
    let q := step 32 d (shown m (a,b))
    restore m d q.1 q.2=(a,b) := by decide +kernel

theorem headers : ∀m, (header m).1=12 ∨ (header m).1=16 ∨ (header m).1=6 ∨
    (header m).1=9 := by decide +kernel

def adjust (m n : Gate.Op) (f : Transition) : Transition := fun d x y =>
  let q := restore m d x y
  permute n (f d q.1 q.2)

theorem update (m n : Gate.Op) (f : Transition) (d a b : Bool) :
    let q := step 32 d (shown m (a,b))
    adjust m n f d q.1 q.2=permute n (f d a b) := by
  dsimp only [adjust]
  have h := reversible m d a b
  dsimp only at h
  rw [h]

/-- Keep ordinary XOR and XNOR available as display markers. In all
other slots a constant high conditional pin has the same effect. -/
def suppress (u : Nat × Bool) : Nat × Bool :=
  if u.1=6 then (16,true) else if u.1=9 then (32,true) else u

theorem silentGate (u : Nat × Bool) : (suppress u).1≠6 ∧ (suppress u).1≠9 := by
  rw [suppress]
  split
  · decide
  split
  · decide
  exact ⟨by assumption,by assumption⟩

theorem sameStep (u : Nat × Bool) (q : Pair) :
    step (suppress u).1 (suppress u).2 q=step u.1 u.2 q := by
  rcases u with ⟨k,d⟩
  rcases q with ⟨a,b⟩
  by_cases h : k=6 ∨ k=9
  · rcases h with rfl|rfl <;> cases a <;> cases b <;> cases d <;> rfl
  rw [suppress,if_neg (by dsimp;omega),if_neg (by dsimp;omega)]

def silenced (p : Program) : Program :=
  fun i => if i%11=0 then p i else suppress (p i)

theorem sameState (p : Program) (a b : Bool) (i : Nat) :
    state (silenced p) a b i=state p a b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [state,state,ih,show silenced p i=if i%11=0 then p i else suppress (p i) by rfl]
    split
    · rfl
    exact sameStep _ _

end Rule30.DrumEast.Lamp.Branch.Filter
