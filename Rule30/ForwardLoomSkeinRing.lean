import Rule30.ForwardLoomSkeinRun

/-! Interpret each run of eight samples as a periodic row. Successive
rows overlap by five samples. The checked initial family consists of
the zero row and all rotations of 11100101. -/
namespace Rule30.ForwardLoom.Skein
open HiddenTile.Holly (Phase)
open Braid.Scan (step110 rule110)

def frame (x : Row) (t : Nat) : Row :=
  fun j => sample x (3*t+(j%8).toNat)

def iterate (v : Row) : Nat → Row
  | 0 => v
  | k+1 => step110 (iterate v k)

def first (i : Phase) : Row := fun j => value i (j%8).toNat
def offsets (i : Phase) : Nat := [0,0,3,6,4,5,1,7,2][i.val]!
def glyph (r : Nat) := (167:Nat).testBit (r%8)

variable {x : Row} {i : Phase}

theorem Ready.initial (g : Ready x i) : frame x 0=first i := by
  funext j
  rw [frame,g.read,Nat.mul_zero,Nat.zero_add];rfl

theorem Ready.offset (g : Ready x i) (a b : Nat) (h : a=b ∨ a=b+8) :
    sample x a=sample x b := by
  rcases h with rfl|rfl
  · rfl
  exact g.recur _

theorem Ready.evolve (g : Ready x i) (t : Nat) :
    frame x (t+1)=step110 (frame x t) := by
  funext j
  let n := 3*t+((j-1)%8).toNat
  have a : sample x (n+1)=frame x t j := by
    apply g.offset
    unfold n
    omega
  have b : sample x (n+2)=frame x t (j+1) := by
    apply g.offset
    unfold n
    omega
  have c : sample x (n+4)=frame x (t+1) j := by
    apply g.offset
    unfold n
    omega
  rw [←c,g.gate,a,b];rfl

theorem Ready.ring (g : Ready x i) (t : Nat) : frame x t=iterate (first i) t := by
  induction t with
  | zero => exact g.initial
  | succ t ih => rw [g.evolve,ih,iterate]

theorem item (i : Phase) (j : Fin 8) :
    value i j.val=if i=1 then false else glyph (offsets i+j.val) := by
  decide +revert +kernel

theorem exact (i : Phase) (j : Int) :
    first i j=if i=1 then false else glyph (offsets i+(j%8).toNat) :=
  item i ⟨(j%8).toNat,by omega⟩

end Rule30.ForwardLoom.Skein
