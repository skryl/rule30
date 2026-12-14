import Rule30.QuickLibrarySealAffine

/-!
Identify a recurring clock on three consecutive rays. There is one
choice of offsets per affine return law, fixed for the entire run.
The background itself supplies the gates. Offsets do not enter the
initial state or the update rule.
-/
namespace Rule30.Quick.Seven.Library.Seal
open Braid

def choose (a : Bool) (x : Bits) := if a then x.2.2 else x.2.1

def flip (x : Bits) : Bits :=
  let (a,b,c) := x
  (!a,b ^^ (!a),c ^^ a)

def mix (x : Bits) : Bits := (x.1,x.2.1,x.2.2 ^^ x.2.1)

def branch (x : Bits) : Bits := (x.1,x.2.1,x.2.2 ^^ (x.1 && x.2.1))

inductive Mode where
  | first
  | second
  | both
  deriving DecidableEq

def Mode.commit (m : Mode) (x : Bits) : Bits :=
  let (a,b,c) := x
  match m with
  | .first => flip x
  | .second => (!a,!b,c ^^ a)
  | .both => (!a,!b,!c)

def mode (s : Keys) : Mode :=
  let (a,b,g,d,_) := s
  if a then .first else if d ^^ (g && b) then .second else .both

structure Times where
  load : Nat
  write : Nat
  xor : Nat
  test : Nat

def times : Keys → Times
  | (false,false,false,false,false) => ⟨62, 124, 210, 259⟩
  | (false,false,false,false,true) => ⟨48, 66, 128, 135⟩
  | (false,false,false,true,false) => ⟨68, 78, 204, 237⟩
  | (false,false,false,true,true) => ⟨48, 66, 128, 135⟩
  | (false,false,true,false,false) => ⟨75, 105, 117, 124⟩
  | (false,false,true,false,true) => ⟨55, 103, 115, 144⟩
  | (false,false,true,true,false) => ⟨75, 105, 117, 124⟩
  | (false,false,true,true,true) => ⟨55, 103, 115, 144⟩
  | (false,true,false,false,false) => ⟨8, 72, 196, 223⟩
  | (false,true,false,false,true) => ⟨120, 138, 200, 207⟩
  | (false,true,false,true,false) => ⟨46, 86, 206, 211⟩
  | (false,true,false,true,true) => ⟨120, 138, 200, 207⟩
  | (false,true,true,false,false) => ⟨3, 33, 45, 52⟩
  | (false,true,true,false,true) => ⟨49, 73, 91, 188⟩
  | (false,true,true,true,false) => ⟨3, 33, 45, 52⟩
  | (false,true,true,true,true) => ⟨65, 177, 189, 196⟩
  | (true,false,false,false,false) => ⟨120, 138, 200, 207⟩
  | (true,false,false,false,true) => ⟨8, 72, 196, 223⟩
  | (true,false,false,true,false) => ⟨134, 196, 282, 331⟩
  | (true,false,false,true,true) => ⟨116, 200, 216, 321⟩
  | (true,false,true,false,false) => ⟨1, 45, 61, 138⟩
  | (true,false,true,false,true) => ⟨121, 145, 163, 260⟩
  | (true,false,true,true,false) => ⟨43, 89, 113, 182⟩
  | (true,false,true,true,true) => ⟨3, 33, 45, 52⟩
  | (true,true,false,false,false) => ⟨44, 128, 144, 249⟩
  | (true,true,false,false,true) => ⟨62, 124, 210, 259⟩
  | (true,true,false,true,false) => ⟨46, 86, 206, 211⟩
  | (true,true,false,true,true) => ⟨48, 66, 128, 135⟩
  | (true,true,true,false,false) => ⟨55, 103, 115, 144⟩
  | (true,true,true,false,true) => ⟨49, 73, 91, 188⟩
  | (true,true,true,true,false) => ⟨75, 105, 117, 124⟩
  | (true,true,true,true,true) => ⟨39, 67, 73, 230⟩

def seq (x : Bits) : Nat → Bits
  | 0 => x
  | t+1 => one (trace t) (trace (t+56)) (seq x t)

theorem order (s : Keys) :
    (times s).load<(times s).write ∧ (times s).write<(times s).xor ∧
    (times s).xor<(times s).test ∧ (times s).test≤331 := by
  rcases s with ⟨a,b,c,d,e⟩
  decide +revert +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem schedule (s : Keys) (x : Bits) :
    let t := times s
    let a := seq x t.load
    seq x t.write=flip a ∧ seq x t.xor=mix (flip a) ∧
    seq x t.test=branch (flip a) ∧ seq (map true s x) t.load=(mode s).commit a := by
  rcases s with ⟨a,b,c,d,e⟩
  rcases x with ⟨u,v,w⟩
  cases a <;> cases b <;> decide +revert +kernel

end Rule30.Quick.Seven.Library.Seal
