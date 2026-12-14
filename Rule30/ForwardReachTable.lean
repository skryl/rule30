import Rule30.ForwardReachCone

/-!
The load, first write and second write dates depend only on the low
five bits of the gap length. The order of each pair also depends only
on these bits. At the second write the selector is the first written
value. Both laws are checked for every possible four-bit input to the
corresponding operation.
-/
namespace Rule30.ForwardReach

structure Plan where
  load : Nat
  write : Nat
  use : Nat
  direct : Bool
  swap : Bool
  deriving DecidableEq, Repr

/-- Index by parity times sixteen plus the arrival phase. -/
def plan (p : Fin 32) : Plan :=
  match p.val with
  | 0 => ⟨3,391,655,true,false⟩
  | 1 => ⟨9,491,1311,false,false⟩
  | 2 => ⟨3,299,1099,true,true⟩
  | 3 => ⟨1,700,1654,true,true⟩
  | 4 => ⟨9,1840,1938,true,false⟩
  | 5 => ⟨3,213,1567,false,true⟩
  | 6 => ⟨9,90,298,true,true⟩
  | 7 => ⟨3,1578,1624,false,true⟩
  | 8 => ⟨0,351,997,false,false⟩
  | 9 => ⟨2,652,712,true,true⟩
  | 10 => ⟨23,702,1234,false,false⟩
  | 11 => ⟨1,441,535,true,true⟩
  | 12 => ⟨11,631,879,false,false⟩
  | 13 => ⟨2,471,1177,true,false⟩
  | 14 => ⟨8,984,1926,false,true⟩
  | 15 => ⟨34,132,1282,false,false⟩
  | 16 => ⟨0,382,490,false,false⟩
  | 17 => ⟨72,1123,1565,false,false⟩
  | 18 => ⟨2,801,1735,true,true⟩
  | 19 => ⟨1,28,116,false,false⟩
  | 20 => ⟨0,599,1423,true,false⟩
  | 21 => ⟨0,1717,2129,true,false⟩
  | 22 => ⟨11,787,2019,false,true⟩
  | 23 => ⟨1,28,116,true,false⟩
  | 24 => ⟨3,1182,1672,true,true⟩
  | 25 => ⟨39,842,974,true,true⟩
  | 26 => ⟨12,1461,1649,true,false⟩
  | 27 => ⟨1,28,116,false,false⟩
  | 28 => ⟨7,1071,1447,false,false⟩
  | 29 => ⟨39,383,1423,false,true⟩
  | 30 => ⟨102,549,1475,true,true⟩
  | _ => ⟨1,28,116,true,false⟩

structure Pair where
  left : Bool
  right : Bool
  deriving DecidableEq, Repr

def Pair.get (v : Pair) (q : Bool) := if q then v.left else v.right

def Pair.toggle (v : Pair) (q : Bool) : Pair := ⟨v.left ^^ q,v.right ^^ !q⟩

def Plan.input (s : Plan) (v : Cells) : Pair :=
  if s.direct then ⟨v.a,v.b⟩ else ⟨v.b,v.a⟩

def Plan.output (s : Plan) (v : Cells) : Pair :=
  if s.swap then ⟨v.d,v.c⟩ else ⟨v.c,v.d⟩

def Plan.chosen (s : Plan) (q : Bool) (v : Cells) := (s.input v).get q

def Plan.result (s : Plan) (q : Bool) (v : Cells) :=
  (s.output v).toggle (s.chosen q v)

/-- Incoming wave, possibly one remaining zero, then the marker at bit zero. -/
def driver (p : Fin 32) (q : Bool) :=
  (wave (delay q+p.val%16) <<< (2-p.val/16)) ||| 1

def continuation (p : Fin 32) (q : Bool) := evolve (driver p q) (plan p).write

def atLoad (p : Fin 32) (q : Bool) (j : Fin 16) :=
  (plan p).input (sample (driver p q) j (plan p).load)

def atWrite (p : Fin 32) (q : Bool) (j : Fin 16) :=
  (plan p).input (sample (driver p q) j (plan p).write)

def atUse (p : Fin 32) (q : Bool) (j : Fin 16) :=
  (plan p).output (sample (continuation p q) j ((plan p).use-(plan p).write))

def Valid (p : Fin 32) :=
  (plan p).load < (plan p).write ∧ (plan p).write < (plan p).use ∧
  (plan p).use ≤ 2129 ∧ ∀ j : Fin 16,
    atLoad p true j=atLoad p false j ∧
    ∀ q : Bool, atWrite p q j=(atLoad p q j).toggle q ∧
      atUse p q j=(plan p).result q (bits j.val)

set_option maxRecDepth 30000
set_option maxHeartbeats 25000000

private theorem entry0 : Valid 0 := by unfold Valid; decide +kernel
private theorem entry1 : Valid 1 := by unfold Valid; decide +kernel
private theorem entry2 : Valid 2 := by unfold Valid; decide +kernel
private theorem entry3 : Valid 3 := by unfold Valid; decide +kernel
private theorem entry4 : Valid 4 := by unfold Valid; decide +kernel
private theorem entry5 : Valid 5 := by unfold Valid; decide +kernel
private theorem entry6 : Valid 6 := by unfold Valid; decide +kernel
private theorem entry7 : Valid 7 := by unfold Valid; decide +kernel
private theorem entry8 : Valid 8 := by unfold Valid; decide +kernel
private theorem entry9 : Valid 9 := by unfold Valid; decide +kernel
private theorem entry10 : Valid 10 := by unfold Valid; decide +kernel
private theorem entry11 : Valid 11 := by unfold Valid; decide +kernel
private theorem entry12 : Valid 12 := by unfold Valid; decide +kernel
private theorem entry13 : Valid 13 := by unfold Valid; decide +kernel
private theorem entry14 : Valid 14 := by unfold Valid; decide +kernel
private theorem entry15 : Valid 15 := by unfold Valid; decide +kernel
private theorem entry16 : Valid 16 := by unfold Valid; decide +kernel
private theorem entry17 : Valid 17 := by unfold Valid; decide +kernel
private theorem entry18 : Valid 18 := by unfold Valid; decide +kernel
private theorem entry19 : Valid 19 := by unfold Valid; decide +kernel
private theorem entry20 : Valid 20 := by unfold Valid; decide +kernel
private theorem entry21 : Valid 21 := by unfold Valid; decide +kernel
private theorem entry22 : Valid 22 := by unfold Valid; decide +kernel
private theorem entry23 : Valid 23 := by unfold Valid; decide +kernel
private theorem entry24 : Valid 24 := by unfold Valid; decide +kernel
private theorem entry25 : Valid 25 := by unfold Valid; decide +kernel
private theorem entry26 : Valid 26 := by unfold Valid; decide +kernel
private theorem entry27 : Valid 27 := by unfold Valid; decide +kernel
private theorem entry28 : Valid 28 := by unfold Valid; decide +kernel
private theorem entry29 : Valid 29 := by unfold Valid; decide +kernel
private theorem entry30 : Valid 30 := by unfold Valid; decide +kernel
private theorem entry31 : Valid 31 := by unfold Valid; decide +kernel

theorem verified (p : Fin 32) : Valid p := by
  match p with
  | ⟨0,_⟩ => exact entry0
  | ⟨1,_⟩ => exact entry1
  | ⟨2,_⟩ => exact entry2
  | ⟨3,_⟩ => exact entry3
  | ⟨4,_⟩ => exact entry4
  | ⟨5,_⟩ => exact entry5
  | ⟨6,_⟩ => exact entry6
  | ⟨7,_⟩ => exact entry7
  | ⟨8,_⟩ => exact entry8
  | ⟨9,_⟩ => exact entry9
  | ⟨10,_⟩ => exact entry10
  | ⟨11,_⟩ => exact entry11
  | ⟨12,_⟩ => exact entry12
  | ⟨13,_⟩ => exact entry13
  | ⟨14,_⟩ => exact entry14
  | ⟨15,_⟩ => exact entry15
  | ⟨16,_⟩ => exact entry16
  | ⟨17,_⟩ => exact entry17
  | ⟨18,_⟩ => exact entry18
  | ⟨19,_⟩ => exact entry19
  | ⟨20,_⟩ => exact entry20
  | ⟨21,_⟩ => exact entry21
  | ⟨22,_⟩ => exact entry22
  | ⟨23,_⟩ => exact entry23
  | ⟨24,_⟩ => exact entry24
  | ⟨25,_⟩ => exact entry25
  | ⟨26,_⟩ => exact entry26
  | ⟨27,_⟩ => exact entry27
  | ⟨28,_⟩ => exact entry28
  | ⟨29,_⟩ => exact entry29
  | ⟨30,_⟩ => exact entry30
  | ⟨31,_⟩ => exact entry31
  | ⟨n+32,_⟩ => omega

end Rule30.ForwardReach
