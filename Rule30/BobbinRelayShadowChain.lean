import Rule30.BobbinRelayShadowRecord

/-!
An AND generator followed by a chain of records at constant spacing.
The header puts its output on ray four. Later latches appear on rays
39, 71, 103, ... . All are written on tick four.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Shadow.Record
open RingScan Control
set_option Elab.async false

abbrev Program := Nat → Op
def base (n : Nat) := 30+32*n
def latch (n : Nat) := base n+9

def stream (o : Program) (s : Tape) : Tape :=
  fun i => word (o (i/32)) (s (i/32)) (i%32)

def start (a b : Bool) (o : Program) (s : Tape) := body a b (stream o s)

theorem piece (o : Program) (s : Tape) (n i : Nat) (hi : i<32) :
    stream o s (32*n+i)=word (o n) (s n) i := by
  rw [stream,show (32*n+i)/32=n by omega,show (32*n+i)%32=i by omega]

theorem card (a b : Bool) (o : Program) (s : Tape) (n i : Nat) (hi : i<32) :
    start a b o s (base n+i)=word (o n) (s n) i := by
  rw [start,body,if_neg (by unfold base;omega),
    show base n+i-30=32*n+i by unfold base;omega,piece o s n _ hi]

theorem reads (a b : Bool) (o : Program) (s : Tape) (n : Nat) :
    start a b o s (base n+source (o n))=s n := by
  have h : source (o n)<32 := by cases o n <;> decide
  rw [card _ _ _ _ _ _ h]
  exact (literal (o n) (s n) ⟨_,h⟩).1.trans (if_pos rfl)

theorem spacing (n : Nat) : base (n+1)=base n+32 := by unfold base;omega

theorem guard (a b : Bool) (o : Program) (s : Tape) (n : Nat)
    (i : Nat) (lo : i<base n) (near : base n≤i+8) : start a b o s i=false := by
  cases n with
  | zero =>
    change i<30 at lo
    change 30≤i+8 at near
    have h (i : Fin 30) : 22≤i.val → (0x31c004:Nat).testBit i.val=false := by
      decide +revert +kernel
    exact (held _ _ _ i (by omega) lo).trans (h ⟨i,lo⟩ (by dsimp;omega))
  | succ n =>
    rw [spacing] at lo near
    let k := i-base n
    have l : k<32 := by unfold k;omega
    have m : 24≤k := by unfold k;omega
    rw [show i=base n+k by unfold k;omega,card _ _ _ _ _ _ l]
    exact (literal (o n) (s n) ⟨k,l⟩).2 m

theorem prepared (a b : Bool) (o : Program) (s : Tape) (n i : Nat) (hi : i<32) :
    steps (start a b o s) 4 (base n+i)=steps (word (o n) (s n)) 4 i := by
  have d := forward (start a b o s) (base n) 4
    (by unfold base;omega) (guard a b o s n)
  exact (congrFun d i).trans (through (card a b o s n) _ _ hi)

theorem contact (a b : Bool) (o : Program) (s : Tape) (n : Nat) :
    steps (start a b o s) 4 (latch n)=s n := by
  rw [latch,prepared _ _ _ _ _ _ (by decide),gate]

/-- A test copy with the original header latch replaced by u and the
subsequent latches replaced by v. Choosing the generated values is
exactly the unedited orbit. -/
def marked (x : Tape) (u : Bool) (v : Tape) : Tape :=
  fun i => if i=4 then u else if 30≤i ∧ (i-30)%32=9 then v ((i-30)/32) else steps x 4 i

theorem label (x : Tape) (u : Bool) (v : Tape) (n : Nat) :
    marked x u v (latch n)=v n := by
  rw [marked,if_neg (by unfold latch base;omega),
    if_pos (by unfold latch base;omega),show (latch n-30)/32=n by unfold latch base;omega]

theorem natural (a b : Bool) (o : Program) (s : Tape) :
    marked (start a b o s) (a && b) s=steps (start a b o s) 4 := by
  funext i
  rw [marked]
  split
  · subst i;exact (live a b _).symm
  split
  · rename_i h
    have e := contact a b o s ((i-30)/32)
    rw [show latch ((i-30)/32)=i by unfold latch base;omega] at e
    exact e.symm
  rfl

theorem block (a b : Bool) (o : Program) (s : Tape) (u : Bool) (v : Tape)
    (n i : Nat) (hi : i<32) :
    drop (marked (start a b o s) u v) (base n) i=written (o n) (s n) (v n) i := by
  rw [drop,written]
  by_cases h : i=9
  · subst i
    exact label _ _ _ n
  rw [if_neg h,marked,if_neg (by unfold base;omega),if_neg (by unfold base;omega),
    prepared _ _ _ _ _ _ hi]

theorem ready (a b : Bool) (o : Program) (s : Tape) (u : Bool) (v : Tape) :
    aligned (marked (start a b o s) u v) 30 u := by
  have same (n i : Nat) (hi : i<30) :
      passes (marked (start a b o s) u v) n i=passes (edit (start a b o s) u) n i := by
    induction n generalizing i with
    | zero => simp only [passes,marked,edit,if_neg (show ¬(30≤i ∧ (i-30)%32=9) by omega)]
    | succ n ih => exact same_prefix ih _ hi
  intro j
  rw [before (same j.val)]
  exact attached a b (stream o s) u j

def fold (o : Program) (u : Bool) (v : Tape) : Nat → Bool
  | 0 => u
  | i+1 => act (o i) (fold o u v i) (v i)

theorem chain (a b : Bool) (o : Program) (s : Tape) (u : Bool) (v : Tape) (n : Nat) :
    aligned (marked (start a b o s) u v) (base n) (fold o u v n) := by
  induction n with
  | zero => exact ready _ _ _ _ _ _
  | succ n ih =>
    rw [spacing,fold]
    exact advance ih (block _ _ _ _ _ _ n)

theorem result (a b : Bool) (o : Program) (s : Tape) (u : Bool) (v : Tape) (n : Nat) :
    passes (marked (start a b o s) u v) 5 (base n-1)=fold o u v n := by
  have h := chain a b o s u v n
  apply out
  rw [Nat.sub_add_cancel (by unfold base;omega)]
  exact h

end Rule30.ForwardLoom.Bobbin.Relay.Shadow.Record
