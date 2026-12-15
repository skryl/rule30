import Rule30.TwoDuplexTape

/-!
A bank holds an ordinary natural in either direct or complemented
base four. With the raw command low the amount is unchanged. With
it high we get INC or DECJZ, including a real output cell that is
high only on an active failed debit. That flag also distinguishes
the wrapped word from a large ordinary result.
-/
namespace Rule30.Two.Duplex
open Ruler Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade

def code (credit : Bool) (k n : Nat) := if credit then mirrored n k else n
def space (credit : Bool) (k n : Nat) := n+credit.toNat<4^k
def cells (credit : Bool) (k n : Nat) := digits (code credit k n) k
def write (credit active : Bool) (n : Nat) :=
  if active then if credit then n+1 else n-1 else n
def failed (credit active : Bool) (n : Nat) := active && !credit && decide (n=0)
def output (credit : Bool) (x : Row) (j : Int) (k : Nat) :=
  if last x j k then 0 else code credit k (closing x j k)
def input (credit : Bool) (x : Row) (j : Int) (k : Nat) :=
  code credit k (opening x j k)

variable {credit active : Bool} {x : Row} {j : Int} {n k : Nat}

theorem length (credit : Bool) (k n : Nat) : (cells credit k n).length=k :=
  digits.length _ _

theorem raw (s : space credit k n) :
    value (cells credit k n)=code credit k n ∧ code credit k (code credit k n)=n := by
  unfold space at s
  have le : code credit k n<4^k := by
    cases credit <;> simp [code,mirrored] at * <;> omega
  rw [cells,digits.valueOf _ _ le]
  refine ⟨rfl,?_⟩
  cases credit <;> simp [code,mirrored] at * <;> omega

theorem register (s : space credit k n) (t : Train x j (cells credit k n)) (a : x j=active) :
    input credit x j k=n ∧ last x j k=failed credit active n ∧
    output credit x j k=write credit active n := by
  obtain ⟨v,e⟩ := raw s
  obtain ⟨i,b,d⟩ := t.correct
  rw [length,v] at i
  rw [length,v,a] at b
  rw [length,v,a] at d
  refine ⟨by rw [input,i,e],?_,?_⟩
  · unfold space at s
    cases credit <;> simp [failed,b,code,mirrored] at * <;> omega
  rw [output,b]
  rw [b] at d
  unfold space at s
  cases active <;> cases credit <;> simp [write,code,mirrored] at s d ⊢
  · exact d
  · omega
  · by_cases z : n=0 <;> simp [z] at d ⊢ <;> omega
  have g : 4^k-1-n≠0 := by omega
  simp [g] at d ⊢
  omega

def atTime (x : Row) (k : Nat) := frame x (8*k)
def pos (j : Int) (k : Nat) := j-16*k

theorem splitBank {ws : List Nat} (s : space credit k n)
    (h : Ready x j (bank (cells credit k n) ++ ws)) (u : x (j+1)=true) (a : x j=active) :
    input credit x j k=n ∧ last x j k=failed credit active n ∧
    output credit x j k=write credit active n ∧
    Ready (atTime x k) (pos j k) ws ∧ atTime x k (pos j k+1)=true := by
  obtain ⟨t,r⟩ := h.bank u
  rw [length] at r
  obtain ⟨i,b,d⟩ := register s t a
  exact ⟨i,b,d,r⟩

theorem point (x : Row) (j : Int) (k : Nat) :
    last x j k=run x (8*k) (j-8*k) := by rw [last,frame];congr 1;omega

end Rule30.Two.Duplex
