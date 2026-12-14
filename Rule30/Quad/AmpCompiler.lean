import Rule30.Quad.AmpInverse

/-!
The desired packets are supplied at eight-tick intervals. Each is
compiled against the same dummy upper marker. The command and the
outcomes of the writes are absent from this inverse scan.
-/
namespace Rule30.Quad.Amp
open Ruler Packet Glider
open Glider.Courier (Below rewind rewind_low rewind_high)

def head : List Op → Op
  | [] => blank
  | g::_ => g

def face (j : Int) (g : Op) : Row := fun i =>
  if i<j then g.pack.testBit (i-(j-14)).toNat else (mark 0 false).testBit (i-j).toNat

def compile (j : Int) : List Op → Row
  | [] => stock j
  | g::gs => rewind (face j g) (compile (j-14) gs) (j-14) 8

def instr (ops : List Op) (k : Nat) := head (ops.drop k)

def cue (ops : List Op) (q : Bool) : Nat → Bool
  | 0 => q
  | k+1 => (instr ops k).next (cue ops q k)

def cursor (j : Int) (k : Nat) := j-14*↑k

def initial (q : Bool) (ops : List Op) : Row := fun i =>
  if i<0 then compile 0 ops i else (mark 0 q).testBit i.toNat

structure Machine (x : Row) (j : Int) (q : Bool) (ops : List Op) : Prop where
  port : Port x j q
  ready : Below x (compile j ops) j

variable {x y : Row} {j : Int} {q u v : Bool} {ops : List Op}

theorem start (q : Bool) (ops : List Op) : Machine (initial q ops) 0 q ops := by
  constructor
  · refine ⟨0,?_⟩
    intro i hi
    rw [initial,if_neg (by omega),show ((0:Int)+↑i).toNat=i by omega]
  intro k hk
  rw [initial,if_pos hk]

theorem consume (j : Int) (ops : List Op) :
    Below (frame (compile j ops) 8) (compile (j-14) (ops.drop 1)) (j-14) := by
  cases ops with
  | nil => exact stock_pass j
  | cons g gs => exact rewind_low _ _ _ _

theorem fixed_left (q : Bool) (ops : List Op) :
    Below (initial q ops) (wall 0) (-506-414*↑ops.length) := by
  have a (j : Int) (w : List Op) : Below (compile j w) (wall j) (j-506-414*↑w.length) := by
    induction w generalizing j with
    | nil => simpa [compile] using stockBelow j
    | cons g w ih =>
      rw [List.length_cons]
      apply wall_back
      intro k hk
      exact (consume j (g::w) k (by omega)).trans (ih (j-14) k hk)
  intro i hi
  exact ((start q ops).ready _ (by omega)).trans (a 0 ops _ (by omega))

theorem fixed_right (q : Bool) (ops : List Op) (i : Int) (hi : 1<i) :
    initial q ops i=false := by
  rw [initial,if_neg (by omega)]
  have e : (mark 0 q) < 2^2 := by cases q <;> decide
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem installed (j : Int) (ops : List Op) : At (compile j ops) j (head ops) := by
  cases ops with
  | nil => exact stockBlank j
  | cons g gs =>
    intro i hi
    rw [compile,rewind_high _ _ _ _ _ (by omega),face,if_pos (by omega),
      show (j-14+↑i-(j-14)).toNat=i by omega]
    rfl

theorem Machine.armed (h : Machine x j q ops) : Armed x j q (head ops) :=
  ⟨h.port,fun i hi => (installed j ops i hi).trans (h.ready _ (by omega)).symm⟩

theorem Machine.substitute (h : Machine x j q ops)
    (e : ∀ lo, Changes (frame x 2) y j u v lo) :
    Machine (frame y 6) (j-14) ((head ops).next q ^^ v) (ops.drop 1) := by
  refine ⟨h.armed.substitute (e _),?_⟩
  intro i hi
  exact (h.armed.data.separate h.ready e _ hi).trans (consume j ops _ hi)

theorem Machine.next (h : Machine x j q ops) :
    Machine (frame x 8) (j-14) ((head ops).next q) (ops.drop 1) := by
  have a := h.substitute (unchanged _ _)
  rwa [←add,Bool.xor_false] at a

theorem Machine.run (h : Machine x j q ops) (k : Nat) :
    Machine (frame x (8*k)) (cursor j k) (cue ops q k) (ops.drop k) := by
  induction k with
  | zero => simpa [cue,origin,cursor] using h
  | succ k ih =>
    rw [Nat.mul_succ,add,cue,show cursor j (k+1)=cursor j k-14 by unfold cursor;omega]
    have b := ih.next
    rw [List.drop_drop] at b
    exact b

theorem cue_flip (ops : List Op) (q v : Bool) (k : Nat) :
    cue ops (q ^^ v) k=(cue ops q k ^^ v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cue,cue,ih,Op.next,Op.next]
    simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem instr_blank (ops : List Op) (k : Nat) (e : ops.length≤k) : instr ops k=blank := by
  rw [instr,List.drop_eq_nil_of_le e]
  rfl

theorem alternate (ops : List Op) (q : Bool) (k : Nat) (e : ops.length≤k) :
    cue ops q (k+1)=(!cue ops q k) := by
  rw [cue,instr_blank _ _ e]
  simp [Op.next,blank]

end Rule30.Quad.Amp
