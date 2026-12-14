import Rule30.WatchedTable

/-!
A second controller alternates six- and four-tick instructions.
Its 155-cell periodic left tail admits arbitrary finite prefixes of
control commands while keeping the same two-site detector enabled.
-/
namespace Rule30.Watched.Control

abbrev Pair := Bool × Bool
abbrev Rail := Nat → Bool

/-- The left-hand input to the word at site 1 is 0111110111. -/
def clock (t : Nat) := (958:Nat).testBit (t%10)
def turn (w : Nat) := ((w >>> 1) &&& 511) ||| ((w &&& 1) <<< 9)
def inverse (p : Nat × Nat) := (turn p.1 ^^^ (p.1 ||| p.2), p.1)
def column : Nat → Nat × Nat
  | 0 => (958,640)
  | i+1 => inverse (column i)

def field (t : Nat) (i : Nat) : Pair :=
  ((column i).1.testBit (t%10),(column i).2.testBit (t%10))

def ground (t : Nat) : Rail := fun i => (field t i).1

theorem zero (t : Nat) : ground t 0=clock t := rfl

theorem period (t : Nat) : ground (t+10)=ground t := by
  funext i
  rw [ground,ground,field,field,show (t+10)%10=t%10 by omega]

theorem periodic (i : Nat) : column (i+155)=column i := by
  induction i with
  | zero => decide +kernel
  | succ i ih => rw [Nat.succ_add,column,ih,column]

private theorem bit (w t : Nat) :
    (turn w).testBit (t%10)=w.testBit ((t+1)%10) := by
  rw [turn,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    show 511=2^9-1 by decide,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases h : t%10<9
  · simp [h,show ¬9≤t%10 by omega,show 1+t%10=(t+1)%10 by omega]
  simp [show t%10=9 by omega,show (t+1)%10=0 by omega]

def push (v : Bool) (r : Pair) := (localRule v r.1 r.2,r.1)

theorem backward (t i : Nat) :
    field t (i+1)=push (ground (t+1) i) (field t i) := by
  simp only [field,column,inverse,Nat.testBit_xor,Nat.testBit_or,bit,
    ground,push,localRule]

private theorem skew (t i : Nat) : field (t+8) (i+31)=field t i := by
  induction i generalizing t with
  | zero =>
    have s : ∀ k : Fin 10, field (k.val+8) (0+31)=field k.val 0 := by decide +kernel
    have v := s ⟨t%10,by omega⟩
    simp only [field,Nat.mod_mod,show (t%10+8)%10=(t+8)%10 by omega] at v
    exact v
  | succ i ih =>
    rw [Nat.succ_add,backward,backward t i,ih,ground,show t+8+1=t+1+8 by omega,ih]
    rfl

def pairs (y : Rail) (p : Pair) : Nat → Pair
  | 0 => p
  | i+1 => push (y i) (pairs y p i)

def shove (y : Rail) (c : Bool) : Rail := fun i => (pairs y (c,false) i).1

theorem head (y : Rail) (c : Bool) : shove y c 0=c := rfl

/-- A prescribed left wall can be produced one step earlier, using
only its terminal values and the new command. -/
theorem restore (t : Nat) : shove (ground (t+1)) (clock t)=ground t := by
  have a : ∀ k : Fin 10,
      push (ground (k.val+1) 0) (clock k.val,false)=field k.val 1 := by decide +kernel
  have b := a ⟨t%10,by omega⟩
  simp only [clock,ground,field,Nat.mod_mod,show (t%10+1)%10=(t+1)%10 by omega] at b
  have m (i : Nat) : pairs (ground (t+1)) (clock t,false) (i+1)=field t (i+1) := by
    induction i with
    | zero => exact b
    | succ i ih => rw [pairs,backward t (i+1),ih]
  funext i
  cases i with
  | zero => rfl
  | succ i => exact congrArg Prod.fst (m i)

def tape : List Bool → Rail
  | [] => ground 0
  | c::cs => shove (tape cs) c

/-- Pairing two inverse steps makes the left input synchronize
uniformly, regardless of the two boundary commands. -/
private def link (y : Rail) (p : Pair × Pair) : Nat → Pair × Pair
  | 0 => p
  | i+1 =>
    let q := link y p i
    (push (y i) q.1,push q.1.1 q.2)

private theorem double (y : Rail) (c d : Bool) (i : Nat) :
    link y ((d,false),(c,false)) i =
      (pairs y (d,false) i,pairs (shove y d) (c,false) i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [link,ih];rfl

private theorem sync (p : Pair × Pair) (i : Nat) :
    link (ground 0) p (i+31) = (field 9 (i+31), field 8 (i+31)) := by
  induction i with
  | zero =>
    rcases p with ⟨⟨a,b⟩,c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  | succ i ih =>
    rw [Nat.succ_add,link,ih,backward 9 (i+31),backward 8 (i+31),period]
    rfl

private theorem suffix {y : Rail} {a : Nat} (h : ∀ i, y (i+a)=ground 0 i)
    (p : Pair × Pair) (i : Nat) :
    link y p (i+a) = link (ground 0) (link y p a) i := by
  induction i with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add,link,ih,h];rfl

theorem two {y : Rail} {a : Nat} (h : ∀ i, y (i+a)=ground 0 i)
    (c d : Bool) (i : Nat) :
    shove (shove y d) c (i+31+a) = ground 0 i := by
  change (pairs (shove y d) (c,false) (i+31+a)).1 = _
  have e := suffix h ((d,false),(c,false)) (i+31)
  rw [double,sync,show 8=0+8 by decide,skew 0 i] at e
  exact congrArg (fun x : Pair × Pair => x.2.1) e

def span (cs : List Bool) := 31*(cs.length/2)

theorem fixed (cs : List Bool) (even : cs.length%2=0) (i : Nat) :
    tape cs (i+span cs)=ground 0 i := by
  match cs with
  | [] => rfl
  | [_] => simp at even
  | c::d::cs =>
    have h := fixed cs (by simp at even;omega)
    rw [tape,tape,show i+span (c::d::cs)=i+31+span cs by simp [span];omega]
    exact two h _ _ _
termination_by cs.length

end Rule30.Watched.Control
