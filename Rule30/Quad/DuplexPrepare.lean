import Rule30.Quad.DuplexInverse

/-!
An input encoder for the two phases. All stages are prepared against
the same dummy zero control. The four low bits of the incoming marker
suffice for the next packet's entire lower preparation.
-/
namespace Rule30.Quad.Duplex
open Ruler Packet Glider
open Glider.Courier (Below rewind rewind_high rewind_low)

def head : List Op → Op
  | [] => idle
  | g::_ => g

def face (j : Int) (a m : Nat) : Row := fun k =>
  if k<j then a.testBit (k-(j-18)).toNat else (header m false).testBit (k-j).toNat

def insert (j : Int) (a m : Nat) (target : Row) :=
  rewind (face j a m) target (j-18) 11

def prepare (j : Int) : List Op → Row
  | [] => stock j
  | g::gs => insert j (beginWord g.f g.d) (base false)
      (insert (j-18) (code g.f).bridge (middle g.f false) (prepare (j-36) gs))

def half (j : Int) : List Op → Row
  | [] => stock (j-18)
  | g::gs => insert (j-18) (code g.f).bridge (middle g.f false) (prepare (j-36) gs)

structure Block (x : Row) (j : Int) (a r : Nat) (target : Row) : Prop where
  data : At x j a
  edge : Has x j 4 r
  next : Below (frame x 11) target (j-18)

variable {x y z : Row} {j : Int} {a m r : Nat} {w : List Op}

theorem dummy (j : Int) (a m : Nat) (x : Row) : Header (insert j a m x) j m false := by
  intro i hi
  rw [insert,rewind_high _ _ _ _ _ (by omega),face,if_neg (by omega),
    show (j+↑i-j).toNat=i by omega]

private theorem assembled (j : Int) (a m : Nat) (x : Row) :
    Block (insert j a m x) j a (m &&& 15) x := by
  refine ⟨?_,?_,rewind_low _ _ _ _⟩
  · intro i hi
    rw [insert,rewind_high _ _ _ _ _ (by omega),face,if_pos (by omega),
      show (j-18+↑i-(j-18)).toNat=i by omega]
  intro i hi
  rw [Nat.testBit_and,(dummy _ _ _ _).split.1 _ (by omega),
    show (15:Nat)=Plan.Packed.ones 4 by decide,Plan.Packed.ones_bit,decide_eq_true hi,
    Bool.and_true]

theorem prepared (j : Int) (w : List Op) :
    Block (prepare j w) j (beginWord (head w).f (head w).d) 14 (half j w) := by
  cases w with
  | nil => exact ⟨stockData _,stockRim _,stock_pass _⟩
  | cons g gs => exact assembled _ _ (base false) _

theorem prepared_half (j : Int) (w : List Op) :
    Block (half j w) (j-18) (code (head w).f).bridge (rim (head w).f)
      (prepare (j-36) (w.drop 1)) := by
  cases w with
  | nil =>
    refine ⟨stockData _,stockRim _,?_⟩
    have a := stock_pass (j-18)
    rw [show j-18-18=j-36 by omega] at a
    rw [show j-18-18=j-36 by omega]
    exact a
  | cons g gs => exact assembled _ _ (middle g.f false) _

theorem Block.read (h : Block x j a r z) (p : Below y x j) : At y j a :=
  fun k hk => (h.data k hk).trans (p _ (by omega)).symm

theorem Block.pass (h : Block x j a r z) (p : Below y x j) (e : Has y j 4 r) :
    Below (frame y 11) z (j-18) :=
  fun k hk => (beyond p e h.edge _ hk).trans (h.next k hk)

end Rule30.Quad.Duplex
