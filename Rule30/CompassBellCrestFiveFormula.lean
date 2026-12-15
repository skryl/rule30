import Rule30.CompassBellCrestFivePacket

/-!
A five-state branching program for NAND formulas. Every instruction
is a constant or one unmodified raw input bit. The repeated subprograms
in the NAND construction process actual incoming states.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Five
open Restart (Bits)

def execute (q : Q) : Bits → Q
  | [] => q
  | b::bs => execute (move b q) bs

theorem append (q : Q) (as bs : Bits) :
    execute q (as++bs)=execute (execute q as) bs := by
  induction as generalizing q with
  | nil => rfl
  | cons a as ih => rw [List.cons_append,execute,execute,ih]

def action (b : Bool) (q : Q) := if b then move false q else q

def Represents (bs : Bits) (b : Bool) := ∀q,execute q bs=action b q

def literal (b : Bool) := [false,false,b,false,b]

def combine {α : Type} (u v : α) (x y : List α) :=
  [v]++x++[v,v]++y++[u,u,v]++x++[u,u,v,v]++y++[v]

theorem atom (b : Bool) : Represents (literal b) b := by
  intro q
  cases b <;> cases q <;> rfl

theorem commutator (a b : Bool) (q : Q) :
    let r := action a (execute q [true])
    let s := action b (execute r [true,true])
    let t := action a (execute s [false,false,true])
    let v := action b (execute t [false,false,true,true])
    execute v [true]=action (!(a && b)) q := by
  cases a <;> cases b <;> cases q <;> decide +kernel

theorem nand {x y : Bits} {a b : Bool} (f : Represents x a) (g : Represents y b) :
    Represents (combine false true x y) (!(a && b)) := by
  intro q
  unfold Represents at f g
  simp only [combine,append,f,g]
  exact commutator a b q

inductive Slot where
  | constant (b : Bool)
  | input (i : Nat)
  deriving DecidableEq

def Slot.read (w : Bits) : Slot → Bool
  | .constant b => b
  | .input i => w[i]?.getD false

inductive Formula where
  | input (i : Nat)
  | nand (x y : Formula)

def Formula.eval (w : Bits) : Formula → Bool
  | .input i => w[i]?.getD false
  | .nand x y => !(x.eval w && y.eval w)

def Formula.program : Formula → List Slot
  | .input i => [.constant false,.constant false,.input i,.constant false,.input i]
  | .nand x y => combine (.constant false) (.constant true) x.program y.program

def Formula.instructions (f : Formula) (w : Bits) := f.program.map (Slot.read w)

theorem Formula.circuit (f : Formula) (w : Bits) :
    Represents (f.instructions w) (f.eval w) := by
  induction f with
  | input i => exact atom _
  | nand x y a b =>
    rw [eval]
    have h := Five.nand a b
    simp only [instructions,program,combine,List.map_append,List.map_cons,List.map_nil,
      Slot.read] at h ⊢
    exact h

def Formula.depth : Formula → Nat
  | .input _ => 0
  | .nand x y => max x.depth y.depth+1

theorem Formula.bound (f : Formula) : 3*f.program.length+11≤26*4^f.depth := by
  induction f with
  | input => exact Nat.le_refl _
  | nand x y a b =>
    have u := Nat.pow_le_pow_right (show 0<4 by decide) (Nat.le_max_left x.depth y.depth)
    have v := Nat.pow_le_pow_right (show 0<4 by decide) (Nat.le_max_right x.depth y.depth)
    simp only [program,combine,List.length_append,List.length_cons,List.length_nil,
      depth,Nat.pow_succ]
    omega

theorem Formula.result (f : Formula) (w : Bits) :
    bit (execute .c (f.instructions w))=f.eval w := by
  rw [f.circuit w .c]
  cases f.eval w <;> rfl

end Rule30.HiddenTile.Difference.Pivot.Five
