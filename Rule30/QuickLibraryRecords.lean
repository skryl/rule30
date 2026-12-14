import Rule30.QuickLibraryTrainCode

/-!
An infinite list of independent pairs, with a repeated addressed read
and half adder on each pair. At the start of every 15-tick cycle every
cell has returned along its own ray. The same two fixed sites see the
sum and carry of successive records 300 ticks apart.
-/
namespace Rule30.Quick.Seven.Library.Train

abbrev Pair := Bool × Bool
abbrev Tape := Int → Pair

def base := 0x9e6dabc053cdb5780a79babc04f375791ee01a5b94ff8e886c93cdb57809e6dabc94f875e02
def leftMask := 0xe7d66e760b4098b275bef3ff0210d1d17e3c6ece98e40000000000000000000000000000000
def rightMask := 3 <<< 214
def record (p : Pair) :=
  base ^^^ (if p.1 then leftMask else 0) ^^^ (if p.2 then rightMask else 0)

theorem separate : leftMask &&& rightMask = 0 := by decide +kernel

theorem literal (a b : Bool) (j : Nat) :
    (record (a,b)).testBit j =
      if leftMask.testBit j then base.testBit j ^^ a else
      if rightMask.testBit j then base.testBit j ^^ b else base.testBit j := by
  have e := congrArg (fun x : Nat => x.testBit j) separate
  simp only [Nat.testBit_and,Nat.zero_testBit] at e
  cases a <;> cases b <;> simp only [record,Nat.testBit_xor,↓reduceIte,Nat.zero_testBit]
  all_goals cases h : leftMask.testBit j <;> cases k : rightMask.testBit j <;>
    simp [h,k] at e ⊢

def belt : Belt Pair where
  width := 300
  enough := by decide
  tile := record
  seam := 0xabc94f875e02
  bound := by rintro ⟨a,b⟩; cases a <;> cases b <;> decide +kernel
  common := by rintro ⟨a,b⟩; cases a <;> cases b <;> decide +kernel
  renew := by rintro ⟨a,b⟩; cases a <;> cases b <;> decide +kernel

def bits : List Pair → List Bool
  | [] => []
  | p::w => p.1::p.2::bits w

def pairs : List Bool → List Pair
  | a::b::w => (a,b)::pairs w
  | _ => []

theorem decode (w : List Pair) : pairs (bits w)=w := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [bits,pairs,ih]

def data := stream (false,false)
def code := belt.encoding (false,false) pairs

theorem encoded (w : List Pair) : code.row (bits w)=belt.row (data w) := by
  rw [code,Belt.encoded,decode]
  rfl

def position (i : Int) (k : Nat) : Int := -300*i+15*↑k

def trace (z : Row) (s : Int) (t j : Nat) := run z t (s+↑j+↑t)

def address (a : Bool) : Nat := if a then 212 else 214

def Works (v : Pair) (r : Nat → Nat → Bool) :=
  let a := v.1
  let b := v.2
  r 0 212=a ∧ r 0 214=b ∧ r 0 215=(!b) ∧
  r 1 212=(!(a && b)) ∧ r 1 214=(a || !b) ∧ r 1 215=(a ^^ b) ∧
  r 1 (address a)=(!b) ∧ r 1 (address (!a))=true ∧
  r 2 212=b ∧ r 2 215=b ∧
  r 3 211=(a && b) ∧ r 3 215=(!(a ^^ b)) ∧
  r 7 208=(a && b) ∧ r 7 215=(a ^^ b) ∧
  r 9 208=(a ^^ b) ∧ r 11 204=(a && b) ∧ r 14 215=b

theorem column (p : Tape) (i : Int) (k t j : Nat) (h : j+2*t<348) :
    trace (run (belt.row p) (15*k)) (position i k) t j=(belt.image (p i) t).testBit j := by
  have a := ((belt.layout p).repeated k).read i t j h
  rw [trace,show position i k=0+↑(15*k:Nat)-↑belt.width*i by
    rw [position, show belt.width=300 by rfl, Int.neg_mul];omega]
  exact a

theorem active (p : Tape) (i : Int) (k : Nat) :
    Works (p i) (trace (run (belt.row p) (15*k)) (position i k)) := by
  have tbl : ∀ q : Pair, Works q (fun t j => (belt.image q t).testBit j) := by
    rintro ⟨a,b⟩; unfold Works; cases a <;> cases b <;> decide +kernel
  have a := tbl (p i)
  unfold Works at a ⊢
  cases h : (p i).1 <;> simp only [h,address,Bool.not_true,Bool.not_false,↓reduceIte] at a ⊢
  all_goals simp (disch := decide) only [column]; exact a

theorem addition (p : Tape) (i : Int) (k : Nat) :
    let z := run (belt.row p) (15*k+7)
    let q := p i
    z (position i k+215)=(q.1 && q.2) ∧ z (position i k+222)=(q.1 ^^ q.2) := by
  have g : ∀ q : Pair, (belt.image q 7).testBit 208=(q.1 && q.2) ∧
      (belt.image q 7).testBit 215=(q.1 ^^ q.2) := by
    rintro ⟨a,b⟩; cases a <;> cases b <;> decide +kernel
  have a := column p i k 7 208 (by decide)
  have b := column p i k 7 215 (by decide)
  dsimp only
  rw [run_add,show position i k+215=position i k+↑(208:Nat)+↑(7:Nat) by omega,
    show position i k+222=position i k+↑(215:Nat)+↑(7:Nat) by omega]
  exact ⟨a.trans (g _).1,b.trans (g _).2⟩

theorem station (p : Tape) (n : Nat) :
    let z := run (belt.row p) (300*n+7)
    z 215=((p n).1 && (p n).2) ∧ z 222=((p n).1 ^^ (p n).2) := by
  have a := addition p n (20*n)
  dsimp only at a
  rw [show 15*(20*n)=300*n by omega,show position n (20*n)=0 by unfold position;omega] at a
  exact a

theorem compile (w : List Pair) (n k : Nat) :
    let z := code.row (bits w)
    Works (data w n) (trace (run z (15*k)) (position n k)) ∧
    (∀ i : Int, run z (15*k) (i+↑(15*k:Nat))=z i) ∧
    (run z (300*n+7) 215=((data w n).1 && (data w n).2)) ∧
    (run z (300*n+7) 222=((data w n).1 ^^ (data w n).2)) := by
  dsimp only
  rw [encoded]
  exact ⟨active _ _ _,belt.restored _ _,station _ _⟩

end Rule30.Quick.Seven.Library.Train
