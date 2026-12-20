import Rule30.TrackSpoolQuadGate

/-! Repeating a literal and its complement rotates the carry
once regardless of the data. Four such rotations give a neutral
panel. A separate tail advances the nested selection exactly
once on active letters, and has no effect on reserve letters. -/
namespace Rule30.TrackSpool.Quad
open HiddenTile.Ivy.Fifo (Word)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def pair (b : Bool) := token b ++ token (!b)
def tile (b : Bool) := Cross.fill (pair b) 4
def turn (q : Q) : Nat → Q
  | 0 => q
  | n+1 => turn (rotate q) n
def patch (P : Word) (p : Bool) (m : Nat) (b : Bool) :=
  if b then
    if m=0 then token true else adjust (change P p false) (change P p true)
  else if m=0 then back else token true
def tail (P : Word) (p : Bool) (m : Nat) (b : Bool) :=
  token b ++ patch P p m b
def update (P : Word) (p : Bool) (m : Nat) (q : Q) (b : Bool) :=
  if m=0 then q else step P p q b
def layer (P : Word) (p : Bool) (r m : Nat) (b : Bool) :=
  Cross.fill (tile b) r ++ tail P p m b
def ribbon (P : Word) (p : Bool) (r m : Nat) : Word → Word
  | [] => terminal
  | b::bs => layer P p r m b ++ ribbon P p r (m-1) bs
def pitch (r : Nat) := 304*r+76

theorem pairWidth (b : Bool) : (pair b).length=76 := by rfl
theorem tileWidth (b : Bool) : (tile b).length=304 := by rfl
theorem tailWidth (P : Word) (p : Bool) (m : Nat) (b : Bool) :
    (tail P p m b).length=76 := by
  rw [tail,List.length_append,tokenWidth,patch]
  split <;> split <;> first | rfl | rw [adjustWidth]

theorem layerWidth (P : Word) (p : Bool) (r m : Nat) (b : Bool) :
    (layer P p r m b).length=pitch r := by
  rw [layer,List.length_append,Cross.size,tileWidth,tailWidth];rfl

theorem extent (P : Word) (p : Bool) (r m : Nat) (v : Word) :
    (ribbon P p r m v).length=pitch r*v.length+41 := by
  induction v generalizing m with
  | nil => rw [List.length_nil,Nat.mul_zero];rfl
  | cons b bs ih =>
    rw [ribbon,List.length_append,layerWidth,ih,List.length_cons,Nat.mul_succ];omega

theorem pairNext (q : Q) (b : Bool) :
    (cross (code q) (pair b)).1=code (rotate q) := by
  rw [pair,Cross.join]
  dsimp only
  rw [(switch q b).1,(switch _ _).1]
  cases b <;> rfl

theorem four (q : Q) (b : Bool) (n : Nat) :
    (cross (code q) (Cross.fill (pair b) n)).1=code (turn q n) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Cross.fill,Cross.join]
    dsimp only
    rw [pairNext,ih];rfl

theorem neutral (q : Q) (b : Bool) :
    (cross (code q) (tile b)).1=code q := by
  rw [tile,four]
  rcases q with ⟨a,h⟩
  cases a <;> cases h <;> rfl

theorem progress (P : Word) (p : Bool) (m : Nat) (q : Q) (b : Bool) :
    (cross (code q) (tail P p m b)).1=code (update P p m q b) := by
  rw [tail,Cross.join]
  dsimp only
  rw [(switch _ _).1,patch,update]
  cases b <;> cases m <;> simp only [Nat.succ_ne_zero,Bool.false_eq_true,↓reduceIte]
  · exact reverse _
  · exact (switch _ _).1
  · exact (switch _ _).1
  · exact correct _ _ _

theorem combine {u v : Word} {q a b : Q} (l : (cross (code q) u).1=code a)
    (d : (cross (code a) v).1=code b) :
    (cross (code q) (u++v)).1=code b := by
  simp only [Cross.join,l,d]

theorem process (P : Word) (p : Bool) (r m : Nat) (q : Q) (b : Bool) :
    (cross (code q) (layer P p r m b)).1=code (update P p m q b) := by
  have h (n : Nat) : (cross (code q) (Cross.fill (tile b) n)).1=code q := by
    induction n with
    | zero => rfl
    | succ n ih => exact combine (neutral q b) ih
  exact combine (h r) (progress P p m q b)

end Rule30.TrackSpool.Quad
