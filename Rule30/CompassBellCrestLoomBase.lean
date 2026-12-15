import Rule30.CompassBellCrestFoldCancel

/-!
A second input language for the same fixed eight-phase table.
The current digit adds one token to an operand. Its opposite
digit adds one token to the other half. This keeps every
pair, pass and candidate command at a public position.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)

def depth : Nat → Nat
  | 0 => 2
  | h+1 => 2*(depth h+1)

def bit : Nat → Bool → Nat → Bool
  | 0,_,_ => false
  | _+1,g,m => g ^^ decide (m%2=1)

def emit (v : Word) := v.flatMap symbol
def twice (u : Word) := u.flatMap (fun b => [b,b])
def dead := [true,false]
def pad (g d : Bool) (u : Word) :=
  if d then twice u else if g then dead++twice u else twice u++dead
def add (b a : Bool) (u : Word) :=
  if a then if b then u++[true] else false::u else u

def core : Nat → Bool → Bool → Nat → Word
  | 0,_,_,_ => [false,true]
  | h+1,g,b,m => add b (bit (h+1) g m)
      (pad g (bit h g (m/2)) (core h g b (m/2)))

variable {u v : Word}

theorem emitJoin (u v : Word) : emit (u++v)=emit u++emit v := List.flatMap_append
theorem emitSize (u : Word) : (emit u).length=4*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    change (symbol b++emit u).length=_
    rw [List.length_append,Fold.size,ih,List.length_cons];omega

theorem twiceSize (u : Word) : (twice u).length=2*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    change (b::b::twice u).length=_
    rw [List.length_cons,List.length_cons,ih,List.length_cons];omega

theorem padSize {n : Nat} (g d : Bool) (p : u.length=n+d.toNat) :
    (pad g d u).length=2*(n+1) := by
  cases g <;> cases d <;>
    simp only [pad,List.length_append,twiceSize,p,show dead.length=2 from rfl,
      Bool.toNat_false,Bool.toNat_true,Bool.false_eq_true,if_false,if_true,Nat.add_zero] <;> omega

theorem coreSize (h : Nat) (g b : Bool) (m : Nat) :
    (core h g b m).length=depth h+(bit h g m).toNat := by
  induction h generalizing m with
  | zero => rfl
  | succ h ih =>
    rw [core,add,depth]
    have a := padSize g _ (ih (m/2))
    cases b <;> cases bit (h+1) g m <;>
      simp only [List.length_append,List.length_cons,List.length_nil,a,Bool.toNat_false,
        Bool.toNat_true,Bool.false_eq_true,if_false,if_true,Nat.add_zero]

theorem raised (u : Word) : Block start start (emit (twice u)) (emit u) := by
  induction u with
  | nil => exact stay _
  | cons b u ih =>
    have q : Block start start (emit [b,b]) (emit [b]) := by
      cases b <;> unfold Block <;> decide +kernel
    change Block _ _ (emit ([b,b]++twice u)) (emit ([b]++u))
    rw [emitJoin,emitJoin]
    exact q.append ih

theorem padded (g d : Bool) (u : Word) : Block start start (emit (pad g d u)) (emit u) := by
  have q : Block start start (emit dead) [] := by unfold Block;decide +kernel
  rw [pad]
  split
  · exact raised _
  split
  · rw [emitJoin];exact q.append (raised u)
  rw [emitJoin]
  simpa only [List.append_nil] using (raised u).append q

theorem left (h : Nat) (g : Bool) (m : Nat) :
    Block start (phase (bit (h+1) g m)) (emit (core (h+1) g true m))
      (emit (core h g true (m/2))) := by
  rw [core,add]
  cases bit (h+1) g m
  · exact padded _ _ _
  rw [if_pos rfl,if_pos rfl,emitJoin]
  have q : Block start (phase true) (emit [true]) [] := by unfold Block;decide +kernel
  simpa only [List.append_nil] using (padded g (bit h g (m/2)) (core h g true (m/2))).append q

theorem right (h : Nat) (g : Bool) (m : Nat) :
    Block (phase (bit (h+1) g m)) start (emit (core (h+1) g false m))
      (emit (core h g false (m/2))) := by
  rw [core,add]
  cases bit (h+1) g m
  · exact padded _ _ _
  have q : Block (phase true) start (emit [false]) [] := by unfold Block;decide +kernel
  exact q.append (padded _ _ _)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
