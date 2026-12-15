import Rule30.TwoSixChainDigit

/-!
A single physical decision chooses the entire return record of a
two-counter instruction. The bus starts with the bit-trit convention,
a halt bit and one-hot program label, then emits all digits.
-/
namespace Rule30.Two.Six.Chain
open Ruler
open Cell (Job)
variable {m : Nat}

def size (z : Job m) := z.count+1

def digitPair (z : Job m) (i : Nat) (u : Fin 3) :=
  port z.mode (prev (data z.xs) i) (data z.xs i) (data z.xs (i+1)) u

def bus (z : Job m) : Bus := fun k =>
  if k=0 then (reversed z.mode,reversed z.mode)
  else if k<m+3 then (z.top (k-1) true,z.top (k-1) false)
  else
    let d := k-(m+3)
    digitPair z (d/3) ⟨d%3,by omega⟩

abbrev Tape := Nat → Bool

def Shows (z : Job m) (a : Tape) (b : Bool) := ∀ k<size z, a k=pick (bus z k) b

def start (z : Job m) (j : Int) :=
  seed j (bus z) (size z) (Cell.sense z.mode z.low).1 (Cell.sense z.mode z.low).2

def scan (x : Row) (j : Int) : Tape := read (frame x 1) j

theorem timing (x : Row) (j : Int) (i : Nat) :
    scan x j i=run x (1+8*(i+1)) (j+5-8*(i+1:Int)) := by
  rw [scan,read,stage,← add,frame]
  congr 1
  unfold addr;omega

theorem finite (z : Job m) (j k : Int) (l : k<j-16*size z ∨ j+3<k) :
    start z j k=false := support _ _ _ l

theorem valid (z : Job m) :
    ((Cell.sense z.mode z.low).1 && (Cell.sense z.mode z.low).2)=false := by
  cases e : z.mode <;> first | rfl | simp [Cell.sense] | skip
  have h : ∀ d : Fin 3, (d.val.testBit 0 && d.val.testBit 1)=false := by decide
  simpa using h ⟨z.low%3,by omega⟩

theorem physical (z : Job m) (j : Int) :
    Ready (frame (start z j) 1) j (bus z) (size z) ∧ run (start z j) 1 (j+1)=z.answer :=
  ⟨ready _ _ _ _ _ (valid z),(launch _ _ _ _ _ (valid z)).1⟩

theorem ordinary (z : Job m) (j : Int) : Shows z (scan (start z j) j) z.answer := by
  intro k l
  obtain ⟨h,t⟩ := physical z j
  exact (h.selected l).trans (congrArg (pick (bus z k)) t)

def edit (z : Job m) (j : Int) (b : Bool) :=
  replace (run (start z j) 1) (j+1) b

theorem one (z : Job m) (j : Int) (b : Bool) (k : Int) (h : k≠j+1) :
    edit z j b k=run (start z j) 1 k := if_neg h

theorem forced (z : Job m) (j : Int) (b : Bool) : Shows z (read (edit z j b) (j+1)) b := by
  intro k l
  have h := (physical z j).1.other b l
  let y := replace (frame (start z j) 1) j b
  have e (i : Int) : edit z j b (1+i)=y i := by
    simp only [edit,replace,y,frame,show i+↑(1:Nat)=j+1 ↔ i=j by omega,show 1+i=i+↑(1:Nat) by omega]
  have c := Tile.cone (edit z j b) y 1 (addr j (k+1)+4+↑(8*(k+1):Nat)) (8*(k+1))
    (fun i _ _ => e i)
  rw [read,stage,frame,show addr (j+1) (k+1)+4+↑(8*(k+1):Nat)=
    1+(addr j (k+1)+4+↑(8*(k+1):Nat)) by unfold addr;omega,c]
  exact h

end Rule30.Two.Six.Chain
