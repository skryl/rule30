import Rule30.TagRelayApexBridge

/-! The same three return programs at every instruction site. Each
has a 26612-tick stationary return, with no timing parameter. -/
namespace Rule30.TagRelay.Apex.Trio
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

inductive Letter
  | even
  | odd
  | drop
deriving DecidableEq, Repr, Inhabited

def command : Letter → Command
  | .even => Bridge.even
  | .odd => Bridge.odd
  | .drop => Bridge.drop

private def code : Letter → Nat
  | .even => 0x35c48be79f2da610
  | .odd => 0x75e602b4fc9a318d
  | .drop => 0xf08cea41362b7d35

def next (c : Letter) (i : Nibble) : Nibble := ⟨(code c >>> (4*i.val))%16,by omega⟩

theorem next_eq (c : Letter) (i : Nibble) : (command c).state i=next c i := by
  cases c
  · rw [command, Bridge.even_at]
    decide +revert +kernel
  · rw [command, Bridge.odd_at]
    decide +revert +kernel
  · rw [command, Bridge.drop_at]
    decide +revert +kernel

theorem cost (c : Letter) : (command c).cost=26612 := by cases c <;> rfl

abbrev Script := List Letter
abbrev Table := Nibble → Nibble

def act : Script → Table
  | [],i => i
  | c::cs,i => act cs (next c i)

theorem act_append (p q : Script) (i : Nibble) : act (p++q) i=act q (act p i) := by
  induction p generalizing i with
  | nil => rfl
  | cons c p ih => simp only [List.cons_append,act,ih]

theorem physical (p : Script) : Sequence.size (p.map command)=26612*p.length ∧
    ∀ i,Sequence.eval (p.map command) i=act p i := by
  induction p with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons c p ih =>
    rw [List.map_cons,Sequence.size,ih.1,cost,List.length_cons]
    refine ⟨by omega,fun i => ?_⟩
    rw [Sequence.eval,ih.2,next_eq,act]

theorem perform (p : Script) {x y : Row} {i : Nibble}
    (h : Ready x (Sequence.lay (p.map command) y) i) :
    Ready (run x (26612*p.length)) y (act p i) := by
  have r := Sequence.send h
  rwa [(physical p).1,(physical p).2] at r

/-- Swap the two endpoints or identify the first with the second. -/
def change (merge : Bool) (a b i : Nibble) :=
  if i=a then b else if merge then i else if i=b then a else i

def bit (n : Nat) := if n%2=0 then Letter.even else Letter.odd

/-- Low bits execute first. -/
def binary : Nat → Nat → Script
  | 0,_ => []
  | k+1,n => bit n::binary k (n/2)

theorem length_binary (k n : Nat) : (binary k n).length=k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [binary,List.length_cons,ih]

theorem binary_append (k m n : Nat) :
    binary (k+m) n=binary k n++binary m (n/2^k) := by
  induction k generalizing n with
  | zero => simp [binary]
  | succ k ih =>
    rw [Nat.succ_add,binary,binary,List.cons_append,ih,Nat.div_div_eq_div_mul,
      Nat.pow_succ,Nat.mul_comm 2]

private theorem one : ∀ b : Bool, ∀ i j : Nibble,
    next (if b then .even else .odd) i=next (if b then .even else .odd) j → i=j := by
  decide +kernel

theorem cancel (k n : Nat) (i j : Nibble) :
    act (binary k n) i=act (binary k n) j → i=j := by
  induction k generalizing n i j with
  | zero => exact fun h => h
  | succ k ih =>
    rw [binary,act,act]
    intro h
    have a := ih _ _ _ h
    unfold bit at a
    split at a
    · exact one true _ _ a
    · exact one false _ _ a

/-- Move the last part of a script to the front. Only the suffix
must be injective, so the first instruction may merge two phases. -/
theorem rotate {p : Script} {k n : Nat} {merge : Bool} {a b : Nibble}
    (h : ∀ i,act (p++binary k n) i=
      change merge (act (binary k n) a) (act (binary k n) b) i) (i : Nibble) :
    act (binary k n++p) i=change merge a b i := by
  apply cancel k n
  rw [act_append,←act_append,h]
  have e : ∀ u v,act (binary k n) u=act (binary k n) v ↔ u=v :=
    fun _ _ => ⟨cancel k n _ _,fun g => congrArg _ g⟩
  simp only [change,e]
  repeat
    first | rfl | split

end Rule30.TagRelay.Apex.Trio
