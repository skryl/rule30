import Rule30.GridProductPhysical

/-!
A local description as a one-bit operation. All four possibilities
(clear, set, hold, invert) are computed directly from six neighbors
of the old result. There is one extra bit recording the control
that supplied the polarities. Retaining it makes decoding invertible.
-/
namespace Rule30.Grid.Product
open Wire (Digits)
open Wire.Peres (Data)

structure Instruction where
  side : Bool
  keep : Bool
  data : Bool
deriving DecidableEq, Repr

def applyOp (q : Instruction) (a : Bool) := q.data ^^ (q.keep && a)

def decode (u v b c d : Bool) : Instruction :=
  let side := if u=v then b else c
  let arg := if u=v then c else b
  let s := polarities u v side
  let use := arg ^^ s.right
  ⟨side,use,d ^^ s.target ^^ (s.left && use)⟩

def encode (u v : Bool) (q : Instruction) : Data :=
  let s := polarities u v q.side
  let arg := q.keep ^^ s.right
  let d := q.data ^^ s.target ^^ (s.left && q.keep)
  if u=v then ⟨q.side,arg,d⟩ else ⟨arg,q.side,d⟩

def op (x : Row) := decode (x 2) (x 3 || x 4) (x 0) (x (-1)) (x (-2))

def rowAt (m : Nat) (p : Data) (w : Digits) (j : Nat) := view m p w (3*j)
def instruction (m : Nat) (p : Data) (w : Digits) (j : Nat) := op (rowAt m p w j)
def state (m : Nat) (p : Data) (w : Digits) (j : Nat) := rowAt m p w j 1

theorem decode_encode (u v : Bool) (q : Instruction) :
    let z := encode u v q
    decode u v z.b z.c z.d=q := by
  have g : ∀ u v a b c,
      let h : Instruction := ⟨a,b,c⟩
      let z := encode u v h
      decode u v z.b z.c z.d=h := by decide
  exact g u v q.side q.keep q.data

theorem encode_decode (u v b c d : Bool) :
    encode u v (decode u v b c d)=⟨b,c,d⟩ := by
  exact (show ∀ u v b c d : Bool,encode u v (decode u v b c d)=⟨b,c,d⟩
    by decide) _ _ _ _ _

theorem localAction (x : Row) : run x 3 1=applyOp (op x) (x 1) := by
  rw [third,op]
  exact (show ∀ a b c d u v : Bool,
    gate u v a b c d=applyOp (decode u v b c d) a by decide) _ _ _ _ _ _

theorem uses (x : Row) : (op x).keep=active x := by
  rw [op,active]
  exact (show ∀ u v b c d : Bool,(decode u v b c d).keep=enabled u v b c
    by decide) _ _ _ _ _

theorem unchanged (x : Row) : op (change x)=op x := rfl

theorem begins (m : Nat) (p : Data) (w : Digits) :
    state m p w 0=(p.d ^^ (p.b && p.c)) := (opens m p w).1

theorem performs (m : Nat) (p : Data) (w : Digits) (j : Nat) :
    state m p w (j+1)=applyOp (instruction m p w j) (state m p w j) := by
  have f := (next_result m p w j).1
  exact f.trans ((third (rowAt m p w j)).symm.trans (localAction _))

theorem feedback (m : Nat) (p : Data) (w : Digits) (j : Nat) :
    let x := rowAt m p w j
    run (change x) 3 1=(state m p w (j+1) ^^ (instruction m p w j).keep) := by
  rw [instruction,uses]
  exact (next_result m p w j).2

theorem equivalent {x y : Row} (h : ∀ i≥1,x i=y i) :
    op x=op y ↔ x 0=y 0 ∧ x (-1)=y (-1) ∧ x (-2)=y (-2) := by
  rw [op,op,h _ (by decide),h _ (by decide),h _ (by decide)]
  constructor
  · intro g
    have z := congrArg (encode (y 2) (y 3 || y 4)) g
    rw [encode_decode,encode_decode] at z
    exact ⟨congrArg Data.b z,congrArg Data.c z,congrArg Data.d z⟩
  rintro ⟨a,b,c⟩
  rw [a,b,c]

end Rule30.Grid.Product
