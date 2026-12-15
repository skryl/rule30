import Rule30.CompassSealScanTail

/-!
The residual tape uses base 64. Starting with the total
residue modulo 13, a finite state updates that residue at each
digit. The current and next residues determine the expected
digit. Residue zero begins the terminal.
-/
namespace Rule30.Rotor.Front.Pair.Compass.SealScan

open Pulse (Word)
open Plan (Target)
open Bell (label sign delta)

def letter (r : Nat) : Option Bool :=
  if r=0 then none else some (decide (r=1 ∨ r=3))

def high (r : Fin 13) := decide (r.val=1 ∨ r.val=3)

def advance (o : Bool) (r : Fin 13) (d : Nat) : Fin 13 :=
  ⟨(r.val+sign o*(63-d))%13,Nat.mod_lt _ (by decide)⟩

theorem name (a : Bool) (h : Option Bool) : letter (label a h)=h := by
  cases h with
  | none => rfl
  | some b => decide +revert +kernel

theorem nonzero (a b : Bool) : label a (some b)≠0 := by decide +revert +kernel

theorem symbol (a b : Bool) (r : Fin 13) (g : r.val=label a (some b)) :
    high r=b := by
  have := name a (some b)
  rw [←g,letter,if_neg (by rw [g];exact nonzero a b)] at this
  exact Option.some.inj this

variable (p : Target)

def active (q : p.Phase) := decide (q=p.mark)

def expected (q : p.Phase) (o : Bool) (r s : Fin 13) :=
  63-delta o (active p q) (high r) (active p (p.inc q)) (letter s.val)

def parse (q : p.Phase) (o : Bool) (r : Fin 13) (n : Nat) :
    Option (Word × Nat) :=
  if r.val=0 then some ([],n) else
  if n=0 then none else
  let d := n%64
  let s := advance o r d
  if r.val=label (active p q) (some (high r)) ∧ d=expected p q o r s then
    (fun a => (high r::a.1,a.2)) <$> parse (p.inc q) (!o) s (n/64)
  else none
termination_by n
decreasing_by omega

def tag (j : Nat) (v : Word) := label (Bell.armed p j) v.head?

def code (j : Nat) (v : Word) := (⟨tag p j v,Bell.low ..⟩ : Fin 13)

theorem color (j : Nat) (v : Word) : letter (tag p j v)=v.head? := name ..

theorem turn (j : Nat) (b : Bool) (v : Word) :
    advance (Bell.odd j) (code p j (b::v)) (Bell.digit p j b v.head?)=
    code p (j+1) v := by
  have g := Bell.small p j b v.head?
  apply Fin.ext
  dsimp only [advance,Bell.digit,code,tag,List.head?_cons]
  rw [show 63-(63-Bell.cost p j b v.head?)=Bell.cost p j b v.head? by omega]
  exact Bell.cancel ..

theorem digit (j : Nat) (b : Bool) (v : Word) :
    expected p (Bell.phase p j) (Bell.odd j) (code p j (b::v)) (code p (j+1) v)=
    Bell.digit p j b v.head? := by
  rw [expected,Sentinel.increment,symbol (Bell.armed p j) b _ rfl]
  dsimp only [code]
  rw [color];rfl

end Rule30.Rotor.Front.Pair.Compass.SealScan
