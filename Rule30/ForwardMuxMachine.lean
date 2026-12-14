import Rule30.ForwardMuxBatch

/-!
Four persistent raw cells L, R, Z and D. The clock phase is visible
in two other cells. At each write, either L or R changes. Their
values in turn decide the write to Z or D. At most one of Z and D
changes. Ray 52, between Z and D, is always arbitrary.
-/
namespace Rule30.ForwardMux
open RingScan
open ForwardWall (Through)

inductive Phase where
  | p0 | p1 | p2 | p3
  deriving DecidableEq, Repr

def Phase.next : Phase → Phase
  | p0 => p1
  | p1 => p2
  | p2 => p3
  | p3 => p0

def Phase.stem : Phase → Nat
  | p0 => 0x4f3629b9c5b9
  | p1 => 0x184f598bc5b9
  | p2 => 0x1dbf9d3d1d9a9
  | p3 => 0x196da7c7bd9a9

def Phase.duration : Phase → Nat
  | p0 => 9760
  | p1 => 12028
  | p2 => 7264
  | p3 => 3716

def phase (x : Tape) : Phase :=
  if x 47 then if x 46 then .p2 else .p3
  else if x 46 then .p0 else .p1

def Anchor (p : Phase) (x : Tape) := Through x p.stem.testBit 48

structure Pair where
  left : Bool
  right : Bool
  deriving DecidableEq, Repr

structure Word where
  first : Pair
  second : Pair
  deriving DecidableEq, Repr

def read (x : Tape) : Word := ⟨⟨x 49,x 50⟩,⟨x 51,x 53⟩⟩

def Pair.get (w : Pair) (q : Bool) := if q then w.left else w.right

def Pair.write (w : Pair) (q on : Bool) : Pair :=
  ⟨w.left ^^ (on && q), w.right ^^ (on && !q)⟩

def Phase.choose (p : Phase) := p == .p3

def Word.address (w : Word) : Phase → Bool
  | .p0 | .p3 => w.first.left
  | .p1 => w.first.right
  | .p2 => w.first.left ^^ w.first.right

def Word.enable (w : Word) : Phase → Bool
  | .p0 => w.first.left || w.second.left
  | .p1 | .p2 => true
  | .p3 => w.first.left || !w.first.right

def Word.next (w : Word) (p : Phase) : Word :=
  ⟨w.first.write p.choose true,w.second.write (w.address p) (w.enable p)⟩

/-- This delay depends on just the phase and the first pair. -/
def Pair.delay (w : Pair) (p : Phase) :=
  let pick (a b c d : Nat) := if w.right then (if w.left then d else c)
    else (if w.left then b else a)
  match p with
  | .p0 => pick 314 48 310 200
  | .p1 => pick 6 312 4 296
  | .p2 => pick 40 104 16 218
  | .p3 => pick 4 60 364 62

def Phase.raw (p : Phase) (t : Nat) := p.stem ||| (t <<< 49)

def Word.code (w : Word) (s : Bool) :=
  w.first.left.toNat + 2*w.first.right.toNat + 4*w.second.left.toNat +
  8*s.toNat + 16*w.second.right.toNat

def Word.seed (w : Word) (p : Phase) (s : Bool) := p.raw (w.code s)

variable {x : Tape} {p : Phase}

theorem Pair.select (w : Pair) (q on : Bool) :
    (w.write q on).get q=(w.get q ^^ on) ∧ (w.write q on).get (!q)=w.get (!q) := by
  cases q <;> simp [get,write]

theorem Pair.bounds (w : Pair) (p : Phase) :
    4≤w.delay p ∧ w.delay p≤364 ∧ w.delay p<p.duration := by
  cases w with
  | mk l r => revert l r;cases p <;> decide

theorem Anchor.phase (e : Anchor p x) : ForwardMux.phase x=p := by
  rw [ForwardMux.phase,e 47 (by decide),e 46 (by decide)]
  cases p <;> decide

theorem raw_low (p : Phase) (t : Nat) : Anchor p (p.raw t).testBit := by
  intro j l
  rw [Phase.raw,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬j≥49)]
  simp

theorem Word.seed_ok (w : Word) (p : Phase) (s : Bool) :
    w.code s<32 ∧ w.seed p s<2^54 ∧ Anchor p (w.seed p s).testBit ∧
    read (w.seed p s).testBit=w ∧ (w.seed p s).testBit 52=s := by
  have z : ∀ a b c d s : Bool,
      let w := Word.mk ⟨a,b⟩ ⟨c,d⟩
      w.code s<32 ∧ w.seed p s<2^54 ∧ read (w.seed p s).testBit=w ∧
        (w.seed p s).testBit 52=s := by
    cases p <;> decide +kernel
  have h := z w.first.left w.first.right w.second.left w.second.right s
  exact ⟨h.1,h.2.1,raw_low _ _,h.2.2⟩

theorem Anchor.canonical (h : Anchor p x) :
    Through x ((read x).seed p (x 52)).testBit 53 := by
  let y := ((read x).seed p (x 52)).testBit
  have a := ((read x).seed_ok p (x 52)).2.2
  have r : read y=read x := a.2.1
  intro j e
  by_cases l : j≤48
  · exact (h _ l).trans (a.1 _ l).symm
  have o : j=49 ∨ j=50 ∨ j=51 ∨ j=52 ∨ j=53 := by omega
  rcases o with rfl|rfl|rfl|rfl|rfl
  · exact congrArg (fun w => w.first.left) r.symm
  · exact congrArg (fun w => w.first.right) r.symm
  · exact congrArg (fun w => w.second.left) r.symm
  · exact a.2.2.symm
  exact congrArg (fun w => w.second.right) r.symm

end Rule30.ForwardMux
