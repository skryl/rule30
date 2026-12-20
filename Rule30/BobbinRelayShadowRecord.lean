import Rule30.BobbinRelayShadowProgram

/-!
Each 32-cell word contributes one independent bit. On tick four the
bit appears at offset nine. At a later read it combines with the
previous output, including when any of the generated bits were
changed in a diagnostic copy.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Shadow.Record
open RingScan Carry Control
set_option Elab.async false

inductive Op where
  | both | nand | either | nor | xor | xnor
  deriving DecidableEq

open Op

def act (o : Op) (q v : Bool) :=
  match o with
  | both => q && v
  | nand => !(q && v)
  | either => q || v
  | nor => !(q || v)
  | Op.xor => q ^^ v
  | xnor => !(q ^^ v)

def mask : Op → Nat
  | both => 0xdf907
  | nand => 0x38fe1c
  | either => 0xefc1c0
  | nor => 0x6fc1c0
  | Op.xor => 0x77cc0
  | xnor => 0x37cc0

def source : Op → Nat
  | both => 7
  | nand => 8
  | _ => 5

def word (o : Op) (b : Bool) : Tape :=
  fun i => (mask o + b.toNat*2^(source o)).testBit i

def written (o : Op) (b v : Bool) : Tape :=
  fun i => if i=9 then v else steps (word o b) 4 i

theorem literal (o : Op) (b : Bool) (i : Fin 32) :
    word o b i.val = (if i.val=source o then b else (mask o).testBit i.val) ∧
    (24 ≤ i.val → word o b i.val=false) := by
  cases o <;> decide +revert +kernel

theorem gate (o : Op) (b : Bool) : steps (word o b) 4 9=b := by
  cases o <;> decide +revert +kernel

def beginAt (j : Nat) (q : Bool) := if j=4 then key q else cold

def aligned (x : Tape) (n : Nat) (q : Bool) :=
  ∀ j : Fin 5, state (passes x j.val) n=beginAt j.val q

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem table (o : Op) (b v q : Bool) (j : Fin 5) :
    carry (beginAt j.val q) (passes (written o b v) j.val) 32 =
      beginAt j.val (act o q v) := by
  cases o <;> decide +revert +kernel

theorem follows {x : Tape} {n : Nat} {q : Bool} (h : aligned x n q)
    (j : Nat) (lo : j≤4) : drop (passes x j) n=passes (drop x n) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have k : state (passes x j) n=cold :=
      (h ⟨j,by omega⟩).trans (if_neg (by change j≠4;omega))
    rw [passes,passes,handover,k,Control.initial,ih (by omega)]

theorem matching {x y : Tape} (eq : ∀ i<32,x i=y i) (q : Carry) (j : Nat) :
    carry q (passes x j) 32=carry q (passes y j) 32 := by
  have e (n i : Nat) (hi : i<32) : passes x n i=passes y n i := by
    induction n generalizing i with
    | zero => exact eq i hi
    | succ n ih => exact same_prefix ih _ hi
  suffices f : ∀ n≤32, carry q (passes x j) n=carry q (passes y j) n from
    f 32 (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih => rw [carry,carry,ih (by omega),e _ _ hn]

theorem advance {x : Tape} {n : Nat} {q : Bool} (h : aligned x n q)
    {o : Op} {b v : Bool} (e : ∀ i<32,drop x n i=written o b v i) :
    aligned x (n+32) (act o q v) := by
  intro j
  rw [along,h j,follows h _ (by have := j.isLt;omega),matching e,table]

theorem out {x : Tape} {n : Nat} {q : Bool} (h : aligned x (n+1) q) :
    passes x 5 n=q := by
  have k : state (passes x 4) (n+1)=key q := h ⟨4,by decide⟩
  rw [passes,scan,k]
  cases q <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Shadow.Record
