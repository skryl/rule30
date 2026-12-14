import Rule30.QuickLibraryProgramData

/-!
All sixteen truth tables use the same output site and time. The opcode
and both operands are also readable at fixed offsets of every record.
Every cell in the encoding is constant or a literal for a fixed opcode.
-/
namespace Rule30.Quick.Seven.Library.Train.Program

structure Word where
  g : Fin 16
  a : Bool
  b : Bool

def tile (q : Word) :=
  let v := table q.g
  v.fixed ^^^ (if q.a then v.left else 0) ^^^ (if q.b then v.right else 0)

def answer (q : Word) := q.g.val.testBit (2*q.a.toNat+q.b.toNat)

theorem disjoint (g : Fin 16) : (table g).left &&& (table g).right=0 :=
  (show ∀ g : Fin 16,(table g).left &&& (table g).right=0 by decide +kernel) g

theorem literal (q : Word) (j : Nat) :
    let v := table q.g
    (tile q).testBit j =
      if v.left.testBit j then v.fixed.testBit j ^^ q.a else
      if v.right.testBit j then v.fixed.testBit j ^^ q.b else v.fixed.testBit j := by
  obtain ⟨g,a,b⟩ := q
  have e := congrArg (fun x : Nat => x.testBit j) (disjoint g)
  simp only [Nat.testBit_and,Nat.zero_testBit] at e
  cases a <;> cases b <;> simp only [tile,Nat.testBit_xor,↓reduceIte,Nat.zero_testBit]
  all_goals cases h : (table g).left.testBit j <;> cases k : (table g).right.testBit j <;>
    simp [h,k] at e ⊢

abbrev Legal (q : Word) :=
  tile q<2^630 ∧ tile q%2^48=0x50c1b8e92806 ∧
  sweep (extend 630 0x50c1b8e92806 (tile q)) 15%2^630=tile q

set_option maxHeartbeats 1000000 in
private theorem verified : ∀ (g : Fin 16) (a b : Bool), Legal ⟨g,a,b⟩ := by decide +kernel

def belt : Belt Word where
  width := 630
  enough := by decide
  tile := tile
  seam := 0x50c1b8e92806
  bound q := (verified q.g q.a q.b).1
  common q := (verified q.g q.a q.b).2.1
  renew q := (verified q.g q.a q.b).2.2

def bits : List Word → List Bool
  | [] => []
  | q::w => q.g.val.testBit 0::q.g.val.testBit 1::q.g.val.testBit 2::q.g.val.testBit 3::
      q.a::q.b::bits w

def number (a b c d : Bool) : Fin 16 :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat,by
    cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

def parse : List Bool → List Word
  | x::y::u::v::a::b::w => ⟨number x y u v,a,b⟩::parse w
  | _ => []

theorem decode (w : List Word) : parse (bits w)=w := by
  have h : ∀ g : Fin 16, number (g.val.testBit 0) (g.val.testBit 1)
      (g.val.testBit 2) (g.val.testBit 3)=g := by decide +kernel
  induction w with
  | nil => rfl
  | cons q w ih => rw [bits,parse,h,ih]

def data := stream (⟨0,false,false⟩ : Word)
def code := belt.encoding ⟨0,false,false⟩ parse

theorem encoded (w : List Word) : code.row (bits w)=belt.row (data w) := by
  rw [code,Belt.encoded,decode]
  rfl

def header (q : Word) (v : Nat → Bool) :=
  v 92=q.g.val.testBit 0 ∧ v 156=q.g.val.testBit 1 ∧
  v 587=q.g.val.testBit 2 ∧ v 551=q.g.val.testBit 3 ∧ v 229=q.a ∧ v 464=q.b

private theorem checked (q : Word) :
    header q (tile q).testBit ∧ (belt.image q 7).testBit 343=answer q := by
  have e : ∀ (g : Fin 16) (a b : Bool),
      header ⟨g,a,b⟩ (tile ⟨g,a,b⟩).testBit ∧
      (belt.image ⟨g,a,b⟩ 7).testBit 343=answer ⟨g,a,b⟩ := by
    unfold header;decide +kernel
  exact e _ _ _

def position (i : Int) (k : Nat) := -630*i+15*↑k

theorem active (p : Int → Word) (i : Int) (k : Nat) :
    let z := run (belt.row p) (15*k)
    let s := position i k
    header (p i) (fun j => z (s+↑j)) ∧ run z 7 (s+350)=answer (p i) := by
  have h := (belt.layout p).repeated k
  have s : (0:Int)+↑(15*k:Nat)-↑belt.width*i=position i k := by
    rw [show belt.width=630 by rfl,position,Int.neg_mul];omega
  have e (j : Nat) (l : j<630) :
      run (belt.row p) (15*k) (position i k+↑j)=(tile (p i)).testBit j := by
    rw [←s];exact h i j l
  dsimp only
  constructor
  · unfold header
    simp (disch := decide) only [e]
    exact (checked _).1
  have a := h.read i 7 343 (by rw [show belt.width=630 by rfl];decide)
  rw [s,show position i k+↑(343:Nat)+↑(7:Nat)=position i k+350 by omega] at a
  exact a.trans (checked _).2

theorem station (p : Int → Word) (n : Nat) :
    let z := run (belt.row p) (630*n)
    header (p n) (fun j => z ↑j) ∧ run z 7 350=answer (p n) := by
  have h := active p n (42*n)
  dsimp only at h
  rw [show 15*(42*n)=630*n by omega,show position n (42*n)=0 by unfold position;omega] at h
  simpa only [Int.zero_add] using h

theorem compile (w : List Word) (n k : Nat) :
    let z := code.row (bits w)
    (∀ i : Int, run z (15*k) (i+↑(15*k:Nat))=z i) ∧
    header (data w n) (fun j => run z (630*n) ↑j) ∧
    run z (630*n+7) 350=answer (data w n) := by
  dsimp only
  rw [encoded,run_add]
  exact ⟨belt.restored _ _,station _ _⟩

end Rule30.Quick.Seven.Library.Train.Program
